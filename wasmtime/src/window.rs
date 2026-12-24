//! An interactive program run with no window, in the order a window host with no
//! input runs it: setup, a picture, then a picture after each frame event.

use crate::{EventValue, Guest, Interactive, Stopped};
use goat::{Scene, SceneCommand, SceneHost};
use std::sync::Arc;

/// What a headless run did.
pub struct Headless {
    /// How many frame events the program took: none if `update` names no such event.
    pub frames: u32,
    /// The last picture drawn.
    pub picture: Vec<SceneCommand>,
    /// What stopped the program, if something did before or during its teardown.
    pub result: Result<(), Stopped>,
}

/// Run `wasm` for `frames` of `frame`, handing each line it prints to `print` as
/// the line is finished, and the line it was writing when it stopped.
pub fn run_headless(
    wasm: &[u8],
    frame: &EventValue,
    frames: u32,
    print: Arc<dyn Fn(String) + Send + Sync>,
) -> Result<Headless, String> {
    let mut guest = Guest::new(wasm, Scene(SceneHost::default()))?;
    guest.store.data_mut().output.sink = Some(print);
    let mut run = Headless {
        frames: 0,
        picture: Vec::new(),
        result: Ok(()),
    };
    let model = match guest.call("goat_setup", ()) {
        Ok(model) => model,
        Err(report) => {
            run.result = Err(halted(&mut guest, report)?);
            return Ok(run);
        }
    };
    let mut program = Interactive::running(guest, model);
    let ended = drive(&mut program, frame, frames, &mut run).and_then(|()| program.tear_down());
    if let Err(report) = ended {
        run.result = Err(halted(program.guest_mut(), report)?);
    }
    Ok(run)
}

fn drive(
    program: &mut Interactive<SceneHost>,
    frame: &EventValue,
    frames: u32,
    run: &mut Headless,
) -> Result<(), String> {
    run.picture = picture(program)?;
    while run.frames < frames && program.send(frame)? {
        run.frames += 1;
        run.picture = picture(program)?;
    }
    Ok(())
}

fn picture(program: &mut Interactive<SceneHost>) -> Result<Vec<SceneCommand>, String> {
    program.draw()?;
    Ok(std::mem::take(&mut program.sink_mut().commands))
}

/// What stopped the call that failed with `report`, after printing any line it was writing.
fn halted(guest: &mut Guest<Scene<SceneHost>>, report: String) -> Result<Stopped, String> {
    let output = &mut guest.store.data_mut().output;
    if !output.line.is_empty() {
        output.finish();
    }
    guest.halted.take().ok_or(report)
}
