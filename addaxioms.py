
#!/usr/bin/env python3

from pathlib import Path
import re
import argparse

# Match theorem and lemma declarations, including modifiers.
DECLARATION_PATTERN = re.compile(
    r"""
    ^\s*
    (?:(?:private|protected|noncomputable|unsafe|partial)\s+)*
    (?:theorem|lemma)\s+
    ([A-Za-z_][A-Za-z0-9_'.]*)
    """,
    re.MULTILINE | re.VERBOSE,
)

NAMESPACE_PATTERN = re.compile(
    r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)

END_NAMESPACE_PATTERN = re.compile(
    r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*(?:--.*)?$",
    re.MULTILINE,
)


def extract_theorems(source: str):
    """Extract theorem/lemma names with their namespace qualification."""

    namespaces = []
    declarations = []
    lines = source.splitlines()

    for line in lines:
        ns_match = NAMESPACE_PATTERN.match(line)
        end_match = END_NAMESPACE_PATTERN.match(line)

        if ns_match:
            namespaces.append(ns_match.group(1))
            continue

        if end_match:
            if namespaces:
                if end_match.group(1):
                    name = end_match.group(1)
                    while namespaces:
                        popped = namespaces.pop()
                        if popped == name or popped.endswith("." + name):
                            break
                else:
                    namespaces.pop()
            continue

        decl_match = DECLARATION_PATTERN.match(line)

        if decl_match:
            name = decl_match.group(1)
            full_name = ".".join(namespaces + [name])
            declarations.append(full_name)

    return list(dict.fromkeys(declarations))


def process_file(path: Path, dry_run=False):
    source = path.read_text(encoding="utf-8")

    # Skip files that already have axiom-printing commands.
    if re.search(r"^\s*#print\s+axioms\b", source, re.MULTILINE):
        print(f"[SKIP] {path}")
        return

    theorems = extract_theorems(source)

    if not theorems:
        print(f"[EMPTY] {path}")
        return

    commands = "\n".join(
        f"#print axioms {name}" for name in theorems
    )

    updated = source.rstrip() + "\n\n" + commands + "\n"

    print(f"[ADD] {path}: {len(theorems)} declarations")

    if not dry_run:
        path.write_text(updated, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(
        description="Append #print axioms commands to Lean files."
    )

    parser.add_argument(
        "root",
        type=Path,
        help="Root directory of Lean corpus",
    )

    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Show what would be modified without writing files",
    )

    args = parser.parse_args()

    files = sorted(args.root.rglob("*.lean"))

    print(f"Found {len(files)} Lean files.")

    for path in files:
        process_file(path, args.dry_run)


if __name__ == "__main__":
    main()
