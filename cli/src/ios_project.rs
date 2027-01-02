//! `goat build --target ios --xcode`: an Xcode project of an interactive
//! program, for the owner to sign with their own team and run on a device
//! (ADR 0043). The project holds the program's LLVM IR and entry code, the
//! UIKit host's Swift sources, the app icon and the runtime library built for
//! each SDK; Xcode compiles and links them and signs the result.

use crate::native_build::{
    IOS_MINIMUM, Platform, Toolchain, bundle_identifier, event_labels, interactive_entry_c,
    is_interactive, write_assets,
};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

const ENTRY: &str = "entry.c";
const PROGRAM: &str = "program.ll";
const DEVICE_LIB: &str = "Runtime/ios/libgoat_native.a";
const SIMULATOR_LIB: &str = "Runtime/ios-sim/libgoat_native.a";

/// One source file the project compiles, and whether Xcode treats it as a
/// source (as opposed to the header it only imports).
struct Source {
    name: String,
    file_type: &'static str,
    compiled: bool,
}

/// The runtime library the project links for each SDK.
pub struct Runtimes {
    pub device: PathBuf,
    /// Without it the project builds for devices only.
    pub simulator: Option<PathBuf>,
}

impl Runtimes {
    fn find(toolchain: &Toolchain, scratch: &Path) -> Result<Runtimes, String> {
        Ok(Runtimes {
            device: toolchain.find_platform_lib(Platform::IosDevice, scratch)?,
            simulator: match toolchain.target_lib {
                Some(_) => None,
                None => toolchain
                    .find_platform_lib(Platform::IosSimulator, scratch)
                    .ok(),
            },
        })
    }
}

/// Writes the Xcode project of the interactive program `ll` into the folder
/// `dir`, named for it, with the runtimes `toolchain` finds. The device's is
/// required.
pub fn export(ll: &str, source: &str, dir: &Path, toolchain: &Toolchain) -> Result<(), String> {
    if !is_interactive(ll) {
        return Err(
            "an Xcode project needs an interactive program (one with init, update and draw)"
                .to_string(),
        );
    }
    let scratch =
        tempfile::tempdir().map_err(|e| format!("cannot make a temporary directory: {e}"))?;
    let runtimes = Runtimes::find(toolchain, scratch.path())?;
    write(ll, source, dir, &runtimes)
}

/// [`export`] for a caller that names the runtimes itself and has checked that
/// `ll` is interactive. Writing runs no compiler or tool. A project goat made
/// at `dir` is replaced; anything else there is refused and left alone.
pub fn write(ll: &str, source: &str, dir: &Path, runtimes: &Runtimes) -> Result<(), String> {
    let name = dir
        .file_name()
        .and_then(|name| name.to_str())
        .filter(|name| !name.is_empty() && !name.contains('$'))
        .ok_or_else(|| {
            format!(
                "{} cannot name a project: choose a name without `$`",
                dir.display()
            )
        })?;
    for lib in [Some(&runtimes.device), runtimes.simulator.as_ref()]
        .into_iter()
        .flatten()
    {
        if !lib.is_file() {
            return Err(format!("no runtime library at {}", lib.display()));
        }
    }
    clear_previous_project(dir, name)?;
    // `create_dir` fails on anything already there, so a failed write removes
    // only a folder made here.
    dir.parent()
        .map_or(Ok(()), std::fs::create_dir_all)
        .and_then(|()| std::fs::create_dir(dir))
        .map_err(|e| format!("cannot make {}: {e}", dir.display()))?;
    let result = write_project(ll, source, dir, name, runtimes);
    if result.is_err() {
        let _ = std::fs::remove_dir_all(dir);
    }
    result
}

fn write_project(
    ll: &str,
    source: &str,
    dir: &Path,
    name: &str,
    runtimes: &Runtimes,
) -> Result<(), String> {
    use goat_native::uikit;
    let sources_dir = dir.join("Sources");
    let project_dir = dir.join(format!("{name}.xcodeproj"));
    for folder in [&sources_dir, &project_dir] {
        std::fs::create_dir_all(folder)
            .map_err(|e| format!("cannot make {}: {e}", folder.display()))?;
    }
    let (header_name, header) = uikit::HEADER;
    let mut files: Vec<(String, Vec<u8>)> = vec![
        (format!("Sources/{header_name}"), header.into()),
        (
            format!("Sources/{ENTRY}"),
            interactive_entry_c(source, ll, &event_labels(ll)).into(),
        ),
        (format!("Sources/{PROGRAM}"), ll.into()),
    ];
    files.extend(
        uikit::SWIFT
            .iter()
            .map(|(file, text)| (format!("Sources/{file}"), (*text).into())),
    );
    for (relative, bytes) in &files {
        let path = dir.join(relative);
        std::fs::write(&path, bytes)
            .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    write_assets(dir)?;
    for (lib, relative) in [
        (Some(&runtimes.device), DEVICE_LIB),
        (runtimes.simulator.as_ref(), SIMULATOR_LIB),
    ] {
        let Some(lib) = lib else { continue };
        let path = dir.join(relative);
        std::fs::create_dir_all(path.parent().expect("a library has a directory"))
            .and_then(|()| std::fs::copy(lib, &path).map(|_| ()))
            .map_err(|e| format!("cannot copy {} to {}: {e}", lib.display(), path.display()))?;
    }
    let sources: Vec<Source> = uikit::SWIFT
        .iter()
        .map(|(file, _)| Source {
            name: (*file).to_string(),
            file_type: "sourcecode.swift",
            compiled: true,
        })
        .chain([
            Source {
                name: ENTRY.into(),
                file_type: "sourcecode.c.c",
                compiled: true,
            },
            Source {
                name: PROGRAM.into(),
                file_type: "sourcecode.asm.llvm",
                compiled: true,
            },
            Source {
                name: header_name.into(),
                file_type: "sourcecode.c.h",
                compiled: false,
            },
        ])
        .collect();
    let pbxproj = project_file(name, &sources, header_name);
    let path = project_dir.join("project.pbxproj");
    std::fs::write(&path, pbxproj).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

/// Removes the project at `dir` if goat made it and it holds nothing added
/// since, and refuses anything else there, so a wrong name cannot delete it. A
/// symlink is never followed.
fn clear_previous_project(dir: &Path, name: &str) -> Result<(), String> {
    let meta = match std::fs::symlink_metadata(dir) {
        Ok(meta) => meta,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(format!("cannot look at {}: {e}", dir.display())),
    };
    let project = format!("{name}.xcodeproj");
    let made_by_goat = meta.is_dir()
        && std::fs::read_to_string(dir.join(&project).join("project.pbxproj"))
            .is_ok_and(|text| text.contains("PRODUCT_BUNDLE_IDENTIFIER = \"local.goat."));
    if !made_by_goat {
        return Err(format!(
            "{} already exists and wasn't made by goat; choose another name or remove it yourself",
            dir.display()
        ));
    }
    if let Some(added) = added_file(dir, &project)? {
        return Err(format!(
            "{} holds {added}, which goat did not write; choose another name or move that file first",
            dir.display()
        ));
    }
    std::fs::remove_dir_all(dir).map_err(|e| format!("cannot replace {}: {e}", dir.display()))
}

/// A file in the project folder or its `Sources` that goat does not write.
fn added_file(dir: &Path, project: &str) -> Result<Option<String>, String> {
    const FINDER: &str = ".DS_Store";
    let top = ["Sources", "Assets.xcassets", "Runtime", project, FINDER];
    let sources: Vec<&str> = goat_native::uikit::SWIFT
        .iter()
        .map(|(file, _)| *file)
        .chain([goat_native::uikit::HEADER.0, ENTRY, PROGRAM, FINDER])
        .collect();
    for (folder, prefix, written) in [
        (dir.to_path_buf(), "", &top[..]),
        (dir.join("Sources"), "Sources/", &sources[..]),
    ] {
        let cannot = |e| format!("cannot read {}: {e}", folder.display());
        for entry in std::fs::read_dir(&folder).map_err(cannot)? {
            let file = entry.map_err(cannot)?.file_name();
            let file = file.to_string_lossy();
            if !written.contains(&file.as_ref()) {
                return Ok(Some(format!("{prefix}{file}")));
            }
        }
    }
    Ok(None)
}

/// A `project.pbxproj` value, quoted.
fn quote(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

/// An object id: 24 hex digits, unique by `kind` and `index`.
fn id(kind: u32, index: usize) -> String {
    format!("{:08X}{:016X}", kind, index)
}

/// The build rule that compiles the program's IR to an object for the SDK and
/// architecture being built, which Xcode then links.
const LL_RULE_SCRIPT: &str = r#""set -e\nmkdir -p \"$(dirname \"$SCRIPT_OUTPUT_FILE_0\")\"\n\"$DT_TOOLCHAIN_DIR/usr/bin/clang\" -c -x ir -O2 -Wno-override-module -target \"$CURRENT_ARCH-apple-ios$IPHONEOS_DEPLOYMENT_TARGET$LLVM_TARGET_TRIPLE_SUFFIX\" -isysroot \"$SDKROOT\" \"$INPUT_FILE_PATH\" -o \"$SCRIPT_OUTPUT_FILE_0\"\n""#;

/// The `project.pbxproj` of the app `name`: one application target that
/// compiles `sources`, links the runtime for the SDK being built and compiles
/// the icon. Signing is automatic with no team, so Xcode asks for one.
fn project_file(name: &str, sources: &[Source], header: &str) -> String {
    const FILE: u32 = 0xA1;
    const BUILD: u32 = 0xA2;
    let bundle_id = quote(&bundle_identifier(name));
    let app = quote(&format!("{name}.app"));
    let name = quote(name);
    let file_refs: String = sources
        .iter()
        .enumerate()
        .map(|(i, s)| {
            format!(
                "\t\t{} = {{isa = PBXFileReference; lastKnownFileType = {}; path = {}; sourceTree = \"<group>\"; }};\n",
                id(FILE, i),
                s.file_type,
                quote(&s.name)
            )
        })
        .collect();
    let build_files: String = sources
        .iter()
        .enumerate()
        .filter(|(_, s)| s.compiled)
        .map(|(i, _)| {
            format!(
                "\t\t{} = {{isa = PBXBuildFile; fileRef = {}; }};\n",
                id(BUILD, i),
                id(FILE, i)
            )
        })
        .collect();
    let group_children: String = sources
        .iter()
        .enumerate()
        .map(|(i, s)| format!("\t\t\t\t{} /* {} */,\n", id(FILE, i), s.name))
        .collect();
    let compile_phase: String = sources
        .iter()
        .enumerate()
        .filter(|(_, s)| s.compiled)
        .map(|(i, s)| format!("\t\t\t\t{} /* {} */,\n", id(BUILD, i), s.name))
        .collect();
    let (assets, assets_build, product_ref) = (id(0xA3, 0), id(0xA3, 1), id(0xA3, 2));
    let (sources_group, products_group, root_group) = (id(0xA4, 0), id(0xA4, 1), id(0xA4, 2));
    let (target, project, source_phase, resource_phase, frame_phase) = (
        id(0xA5, 0),
        id(0xA5, 1),
        id(0xA5, 2),
        id(0xA5, 3),
        id(0xA5, 4),
    );
    let ll_rule = id(0xA8, 0);
    let (project_list, target_list) = (id(0xA6, 0), id(0xA6, 1));
    let (project_debug, project_release, target_debug, target_release) =
        (id(0xA7, 0), id(0xA7, 1), id(0xA7, 2), id(0xA7, 3));
    let configs = |config: &str| {
        format!(
            "\t\t{} = {{\n\t\t\tisa = XCBuildConfiguration;\n\t\t\tbuildSettings = {{\n{}\t\t\t}};\n\t\t\tname = {config};\n\t\t}};\n",
            if config == "Debug" {
                &project_debug
            } else {
                &project_release
            },
            project_settings(config)
        )
    };
    let target_config = |config: &str| {
        format!(
            "\t\t{} = {{\n\t\t\tisa = XCBuildConfiguration;\n\t\t\tbuildSettings = {{\n{}\t\t\t}};\n\t\t\tname = {config};\n\t\t}};\n",
            if config == "Debug" {
                &target_debug
            } else {
                &target_release
            },
            target_settings(&name, &bundle_id, header)
        )
    };
    format!(
        "// !$*UTF8*$!\n{{\n\tarchiveVersion = 1;\n\tclasses = {{\n\t}};\n\tobjectVersion = 56;\n\tobjects = {{\n\n\
/* Begin PBXBuildRule section */\n\t\t{ll_rule} = {{\n\t\t\tisa = PBXBuildRule;\n\t\t\tcompilerSpec = com.apple.compilers.proxy.script;\n\t\t\tfilePatterns = \"*.ll\";\n\t\t\tfileType = pattern.proxy;\n\t\t\tinputFiles = (\n\t\t\t);\n\t\t\tisEditable = 1;\n\t\t\toutputFiles = (\n\t\t\t\t\"$(DERIVED_FILE_DIR)/$(CURRENT_ARCH)/$(INPUT_FILE_BASE).o\",\n\t\t\t);\n\t\t\tscript = {LL_RULE_SCRIPT};\n\t\t}};\n/* End PBXBuildRule section */\n\n\
/* Begin PBXBuildFile section */\n{build_files}\t\t{assets_build} = {{isa = PBXBuildFile; fileRef = {assets}; }};\n/* End PBXBuildFile section */\n\n\
/* Begin PBXFileReference section */\n{file_refs}\t\t{assets} = {{isa = PBXFileReference; lastKnownFileType = folder.assetcatalog; path = Assets.xcassets; sourceTree = \"<group>\"; }};\n\t\t{product_ref} = {{isa = PBXFileReference; explicitFileType = wrapper.application; includeInIndex = 0; path = {app}; sourceTree = BUILT_PRODUCTS_DIR; }};\n/* End PBXFileReference section */\n\n\
/* Begin PBXFrameworksBuildPhase section */\n\t\t{frame_phase} = {{\n\t\t\tisa = PBXFrameworksBuildPhase;\n\t\t\tbuildActionMask = 2147483647;\n\t\t\tfiles = (\n\t\t\t);\n\t\t\trunOnlyForDeploymentPostprocessing = 0;\n\t\t}};\n/* End PBXFrameworksBuildPhase section */\n\n\
/* Begin PBXGroup section */\n\t\t{root_group} = {{\n\t\t\tisa = PBXGroup;\n\t\t\tchildren = (\n\t\t\t\t{sources_group},\n\t\t\t\t{assets},\n\t\t\t\t{products_group},\n\t\t\t);\n\t\t\tsourceTree = \"<group>\";\n\t\t}};\n\t\t{sources_group} = {{\n\t\t\tisa = PBXGroup;\n\t\t\tchildren = (\n{group_children}\t\t\t);\n\t\t\tpath = Sources;\n\t\t\tsourceTree = \"<group>\";\n\t\t}};\n\t\t{products_group} = {{\n\t\t\tisa = PBXGroup;\n\t\t\tchildren = (\n\t\t\t\t{product_ref},\n\t\t\t);\n\t\t\tname = Products;\n\t\t\tsourceTree = \"<group>\";\n\t\t}};\n/* End PBXGroup section */\n\n\
/* Begin PBXNativeTarget section */\n\t\t{target} = {{\n\t\t\tisa = PBXNativeTarget;\n\t\t\tbuildConfigurationList = {target_list};\n\t\t\tbuildPhases = (\n\t\t\t\t{source_phase},\n\t\t\t\t{frame_phase},\n\t\t\t\t{resource_phase},\n\t\t\t);\n\t\t\tbuildRules = (\n\t\t\t\t{ll_rule},\n\t\t\t);\n\t\t\tdependencies = (\n\t\t\t);\n\t\t\tname = {name};\n\t\t\tproductName = {name};\n\t\t\tproductReference = {product_ref};\n\t\t\tproductType = \"com.apple.product-type.application\";\n\t\t}};\n/* End PBXNativeTarget section */\n\n\
/* Begin PBXProject section */\n\t\t{project} = {{\n\t\t\tisa = PBXProject;\n\t\t\tattributes = {{\n\t\t\t\tBuildIndependentTargetsInParallel = 1;\n\t\t\t\tLastUpgradeCheck = 2700;\n\t\t\t}};\n\t\t\tbuildConfigurationList = {project_list};\n\t\t\tcompatibilityVersion = \"Xcode 14.0\";\n\t\t\tdevelopmentRegion = en;\n\t\t\thasScannedForEncodings = 0;\n\t\t\tknownRegions = (\n\t\t\t\ten,\n\t\t\t\tBase,\n\t\t\t);\n\t\t\tmainGroup = {root_group};\n\t\t\tproductRefGroup = {products_group};\n\t\t\tprojectDirPath = \"\";\n\t\t\tprojectRoot = \"\";\n\t\t\ttargets = (\n\t\t\t\t{target},\n\t\t\t);\n\t\t}};\n/* End PBXProject section */\n\n\
/* Begin PBXResourcesBuildPhase section */\n\t\t{resource_phase} = {{\n\t\t\tisa = PBXResourcesBuildPhase;\n\t\t\tbuildActionMask = 2147483647;\n\t\t\tfiles = (\n\t\t\t\t{assets_build},\n\t\t\t);\n\t\t\trunOnlyForDeploymentPostprocessing = 0;\n\t\t}};\n/* End PBXResourcesBuildPhase section */\n\n\
/* Begin PBXSourcesBuildPhase section */\n\t\t{source_phase} = {{\n\t\t\tisa = PBXSourcesBuildPhase;\n\t\t\tbuildActionMask = 2147483647;\n\t\t\tfiles = (\n{compile_phase}\t\t\t);\n\t\t\trunOnlyForDeploymentPostprocessing = 0;\n\t\t}};\n/* End PBXSourcesBuildPhase section */\n\n\
/* Begin XCBuildConfiguration section */\n{}{}{}{}/* End XCBuildConfiguration section */\n\n\
/* Begin XCConfigurationList section */\n\t\t{project_list} = {{\n\t\t\tisa = XCConfigurationList;\n\t\t\tbuildConfigurations = (\n\t\t\t\t{project_debug},\n\t\t\t\t{project_release},\n\t\t\t);\n\t\t\tdefaultConfigurationIsVisible = 0;\n\t\t\tdefaultConfigurationName = Release;\n\t\t}};\n\t\t{target_list} = {{\n\t\t\tisa = XCConfigurationList;\n\t\t\tbuildConfigurations = (\n\t\t\t\t{target_debug},\n\t\t\t\t{target_release},\n\t\t\t);\n\t\t\tdefaultConfigurationIsVisible = 0;\n\t\t\tdefaultConfigurationName = Release;\n\t\t}};\n/* End XCConfigurationList section */\n\t}};\n\trootObject = {project};\n}}\n",
        configs("Debug"),
        configs("Release"),
        target_config("Debug"),
        target_config("Release"),
    )
}

/// The build settings every target of the project inherits.
fn project_settings(config: &str) -> String {
    let optimization = if config == "Debug" { "-Onone" } else { "-O" };
    let c_level = if config == "Debug" { "0" } else { "s" };
    format!(
        "\t\t\t\tSDKROOT = iphoneos;\n\
\t\t\t\tIPHONEOS_DEPLOYMENT_TARGET = {IOS_MINIMUM};\n\
\t\t\t\tSUPPORTED_PLATFORMS = \"iphoneos iphonesimulator\";\n\
\t\t\t\tARCHS = arm64;\n\
\t\t\t\tGCC_OPTIMIZATION_LEVEL = {c_level};\n\
\t\t\t\tSWIFT_OPTIMIZATION_LEVEL = \"{optimization}\";\n\
\t\t\t\tSWIFT_VERSION = 5.0;\n\
\t\t\t\tCLANG_ENABLE_MODULES = YES;\n"
    )
}

/// The app target's settings: no team (the owner sets theirs in Xcode), the
/// bridging header, and the runtime library for whichever SDK is being built.
fn target_settings(name: &str, bundle_id: &str, header: &str) -> String {
    format!(
        "\t\t\t\tPRODUCT_NAME = {name};\n\
\t\t\t\tPRODUCT_BUNDLE_IDENTIFIER = {bundle_id};\n\
\t\t\t\tPRODUCT_MODULE_NAME = GoatApp;\n\
\t\t\t\tMARKETING_VERSION = 1.0;\n\
\t\t\t\tCURRENT_PROJECT_VERSION = 1;\n\
\t\t\t\tCODE_SIGN_STYLE = Automatic;\n\
\t\t\t\tTARGETED_DEVICE_FAMILY = \"1,2\";\n\
\t\t\t\tGENERATE_INFOPLIST_FILE = YES;\n\
\t\t\t\tINFOPLIST_KEY_UILaunchScreen_Generation = YES;\n\
\t\t\t\tINFOPLIST_KEY_UIApplicationSceneManifest_Generation = YES;\n\
\t\t\t\tINFOPLIST_KEY_UISupportedInterfaceOrientations = \"UIInterfaceOrientationPortrait UIInterfaceOrientationPortraitUpsideDown UIInterfaceOrientationLandscapeLeft UIInterfaceOrientationLandscapeRight\";\n\
\t\t\t\tASSETCATALOG_COMPILER_APPICON_NAME = AppIcon;\n\
\t\t\t\tSWIFT_OBJC_BRIDGING_HEADER = Sources/{header};\n\
\t\t\t\tHEADER_SEARCH_PATHS = \"$(SRCROOT)/Sources\";\n\
\t\t\t\t\"OTHER_LDFLAGS[sdk=iphoneos*]\" = (\"$(SRCROOT)/{DEVICE_LIB}\", \"-liconv\");\n\
\t\t\t\t\"OTHER_LDFLAGS[sdk=iphonesimulator*]\" = (\"$(SRCROOT)/{SIMULATOR_LIB}\", \"-liconv\");\n"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ids_are_24_hex_digits_and_differ_by_kind_and_index() {
        let ids = [id(0xA1, 0), id(0xA1, 1), id(0xA2, 0)];
        assert!(ids.iter().all(|id| id.len() == 24));
        assert_eq!(
            ids.iter().collect::<std::collections::HashSet<_>>().len(),
            3
        );
    }
}
