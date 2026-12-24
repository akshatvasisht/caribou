use crate::wire::Res;
use std::io::ErrorKind;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

const OWNER_MAY_ALL: u32 = 0o700;

pub fn entries(folder: &Path) -> Res<Vec<PathBuf>> {
    let list = std::fs::read_dir(folder)?;
    list.map(|e| Ok(e?.path())).collect()
}

/// Holds code and commands, which other users of the machine have no business with.
pub fn make_private(folder: &Path) -> Res<()> {
    let mut maker = std::fs::DirBuilder::new();
    Ok(maker.recursive(true).mode(OWNER_MAY_ALL).create(folder)?)
}

/// What a linked folder leads to may be the owner's own files, which no job may delete or carry off.
pub fn check_no_link_above(top: &Path, path: &Path) -> Res<()> {
    let mut above = path.ancestors().skip(1);
    let link = above.find(|part| *part != Path::new("") && top.join(part).is_symlink());
    link.map_or(Ok(()), |link| {
        let (path, link) = (path.display(), link.display());
        Err(format!("{path}: {link} is a link, which may lead out of the project").into())
    })
}

fn unlock(path: &Path) {
    let Ok(found) = path.symlink_metadata() else {
        return;
    };
    if found.is_dir() {
        let mode = found.permissions().mode() | OWNER_MAY_ALL;
        let _ = std::fs::set_permissions(path, PermissionsExt::from_mode(mode));
        entries(path)
            .unwrap_or_default()
            .iter()
            .for_each(|p| unlock(p));
    }
}

/// Also deletes what a command made read-only, as Go does with its module cache.
pub fn delete(path: &Path) -> Res<()> {
    let once = || match path.symlink_metadata() {
        Ok(found) if found.is_dir() => std::fs::remove_dir_all(path),
        _ => std::fs::remove_file(path),
    };
    let gone = once().or_else(|e| {
        if e.kind() != ErrorKind::PermissionDenied {
            return Err(e);
        }
        unlock(path);
        once()
    });
    match gone {
        Err(e) if ![ErrorKind::NotFound, ErrorKind::NotADirectory].contains(&e.kind()) => {
            Err(e.into())
        }
        _ => Ok(()),
    }
}

/// Works even when something inside cannot be deleted, such as a file that belongs to root.
pub fn move_into(path: &Path, trash: &Path) -> Res<PathBuf> {
    if let Ok(found) = path.symlink_metadata() {
        let mode = found.permissions().mode() | OWNER_MAY_ALL;
        std::fs::set_permissions(path, PermissionsExt::from_mode(mode))?;
    }
    let age = SystemTime::now().duration_since(UNIX_EPOCH)?;
    let to = trash.join(age.as_nanos().to_string());
    std::fs::rename(path, &to)?;
    Ok(to)
}
