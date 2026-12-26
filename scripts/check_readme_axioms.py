#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify verbatim #print axioms parity between README.md and evidence/verify_axioms_output.txt."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
AXIOMS = ROOT / "evidence" / "verify_axioms_output.txt"

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    if not AXIOMS.exists():
        print(f"ERROR: missing {AXIOMS}", file=sys.stderr)
        return 1
    if not README.exists():
        print(f"ERROR: missing {README}", file=sys.stderr)
        return 1

    committed = AXIOMS.read_text(encoding="utf-8").replace("\r\n", "\n").strip()
    readme_text = README.read_text(encoding="utf-8").replace("\r\n", "\n")

    m = re.search(
        r"<!-- VERIFY_AXIOMS:START -->\s*```text\n(.*?)\n```\s*<!-- VERIFY_AXIOMS:END -->",
        readme_text,
        re.DOTALL,
    )
    if not m:
        print("ERROR: README.md missing VERIFY_AXIOMS block markers", file=sys.stderr)
        return 1

    readme_block = m.group(1).strip()
    if readme_block != committed:
        print("ERROR: README.md VERIFY_AXIOMS block differs from evidence/verify_axioms_output.txt", file=sys.stderr)
        return 1

    # Audit every axiom dependency line strictly against ALLOWED
    decls = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", committed, re.DOTALL)
    no_ax = re.findall(r"'([^']+)'\s+does not depend on any axioms", committed)
    total = len(decls) + len(no_ax)
    if total == 0:
        print("ERROR: zero declarations parsed from verify_axioms_output.txt", file=sys.stderr)
        return 1

    for name, ax_str in decls:
        axs = [a.strip() for a in ax_str.split(",") if a.strip()]
        bad = [a for a in axs if a not in ALLOWED]
        if bad:
            print(f"ERROR: forbidden axiom(s) {bad} on {name}", file=sys.stderr)
            return 1

    print(f"OK: README.md verbatim axioms match evidence/verify_axioms_output.txt ({total} declarations, all within {sorted(ALLOWED)}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
