#[test]
fn comments_are_one_line_and_only_for_items() {
    let root = env!("CARGO_MANIFEST_DIR");
    for dir in ["src", "tests"] {
        for entry in std::fs::read_dir(format!("{root}/{dir}")).unwrap() {
            let path = entry.unwrap().path();
            let holds_help_text = path.ends_with("src/main.rs");
            let mut after_comment = false;
            for (number, line) in std::fs::read_to_string(&path).unwrap().lines().enumerate() {
                let line = line.trim_start();
                let comment =
                    line.starts_with(concat!("/", "/")) || line.contains(concat!(" /", "/ "));
                assert!(
                    !comment || line.starts_with("///") && (!after_comment || holds_help_text),
                    "{}:{}: remove this comment. If it excuses a workaround, fix the cause. If it \
                     states a constraint, put it in a type, a name or a test. Only a fact from \
                     outside that none of these can show may stay, as one `///` line",
                    path.display(),
                    number + 1
                );
                after_comment = comment;
            }
        }
    }
}

#[test]
fn times_are_named() {
    let root = env!("CARGO_MANIFEST_DIR");
    for entry in std::fs::read_dir(format!("{root}/src")).unwrap() {
        let path = entry.unwrap().path();
        for (number, line) in std::fs::read_to_string(&path).unwrap().lines().enumerate() {
            let literal = line.split("Duration::from_").skip(1).any(|rest| {
                let value = rest.split_once('(').map_or("", |(_, value)| value);
                value.starts_with(|c: char| c.is_ascii_digit())
            });
            assert!(
                !literal || line.contains("const "),
                "{}:{}: give this time a name in a `const`, or use the one there is",
                path.display(),
                number + 1
            );
        }
    }
}
