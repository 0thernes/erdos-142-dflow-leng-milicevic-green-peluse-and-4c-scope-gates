#!/usr/bin/env python3
"""Check that README.md's verbatim `#print axioms` block matches audit_artifacts/verify_axioms_output.txt."""

import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def main() -> int:
    axioms_file = REPO_ROOT.joinpath("audit_artifacts").joinpath("verify_axioms_output.txt")
    readme_file = REPO_ROOT.joinpath("README.md")
    assert axioms_file.exists(), "Missing audit_artifacts/verify_axioms_output.txt"
    assert readme_file.exists(), "Missing README.md"

    expected = "\n".join(
        line.strip()
        for line in axioms_file.read_text(encoding="utf-8").splitlines()
        if line.strip()
    )
    readme = readme_file.read_text(encoding="utf-8")
    m = re.search(
        r"<!-- AXIOMS_BEGIN -->\s*```text\s*(.*?)\s*```\s*<!-- AXIOMS_END -->",
        readme,
        flags=re.DOTALL,
    )
    if not m:
        print("ERROR: Could not locate <!-- AXIOMS_BEGIN --> ... <!-- AXIOMS_END --> block in README.md")
        return 1
    actual = "\n".join(line.strip() for line in m.group(1).splitlines() if line.strip())
    if actual != expected:
        print("ERROR: README.md verbatim axioms block drifted from audit_artifacts/verify_axioms_output.txt!")
        return 1
    print(f"PASS: README.md verbatim axioms block matches audit_artifacts/verify_axioms_output.txt ({len(expected.splitlines())} lines).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
