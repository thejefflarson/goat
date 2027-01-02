// What a line of the board's console says that the person should be told apart
// from the console itself. firmware/esp32 and board/src/driver.rs print them.
export function verdict(line: string): string | null {
  if (line.startsWith("goat: load failed") || line.startsWith("goat: instantiate failed")) {
    return "This program is too big for this board: it could not load it. Make the program smaller and flash again.";
  }
  if (line.startsWith("goat: no program stored") || line.startsWith("goat: the stored program is damaged")) {
    return "The board has no program it can run. Click Flash again.";
  }
  if (line.includes("waiting for download")) {
    return "The board is still in download mode. Press its RESET button to start your program.";
  }
  return null;
}

// Splits a stream of console text into lines, keeping the unfinished one. A
// verdict line starts a line, so the unfinished one needs only its start.
export function lines(onLine: (line: string) => void): (text: string) => void {
  let rest = "";
  return (text) => {
    const parts = (rest + text).split("\n");
    rest = parts.pop()!.slice(0, 200);
    for (const part of parts) onLine(part.replace(/\r$/, ""));
  };
}
