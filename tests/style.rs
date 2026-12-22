#[test]
fn comments_are_only_for_items() {
    let root = env!("CARGO_MANIFEST_DIR");
    for dir in ["src", "tests"] {
        for entry in std::fs::read_dir(format!("{root}/{dir}")).unwrap() {
            let path = entry.unwrap().path();
            for (number, line) in std::fs::read_to_string(&path).unwrap().lines().enumerate() {
                let line = line.trim_start();
                let comment =
                    line.starts_with(concat!("/", "/")) || line.contains(concat!(" /", "/ "));
                assert!(
                    !comment || line.starts_with("///"),
                    "{}:{}: remove this comment. If it excuses a workaround, fix the cause. If it \
                     states a constraint, put it in a type, a name or the item's `///` line",
                    path.display(),
                    number + 1
                );
            }
        }
    }
}
