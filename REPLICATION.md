# Independent Replication Guide (`REPLICATION.md`)

Requires pinned [`leanprover/lean4:v4.36.0`](lean-toolchain) (installed via `elan`), Python 3.9+, and standard `sha256sum`. Zero Mathlib and zero external Lean dependencies are downloaded.

## 1. Clean Build & Independent Kernel Replay

```bash
# 1. Build the entire zero-Mathlib Lean 4.36.0 library, Palomar interfaces, and axiom audit
lake build Wave9Sovereign Challenge Solution VerifyAxioms

# 2. Replay the compiled environment in a fresh independent Lean kernel checker
lake env leanchecker --fresh Wave9Sovereign
lake env leanchecker --fresh Solution
```

## 2. Live Axiom & README Drift Verification

```bash
# 3. Verify live #print axioms matches committed evidence/verify_axioms_output.txt byte-for-byte
lake env lean VerifyAxioms.lean > /tmp/verify_axioms_live.txt
diff -u evidence/verify_axioms_output.txt /tmp/verify_axioms_live.txt

# 4. Verify README.md verbatim axioms block matches evidence/verify_axioms_output.txt
python3 scripts/check_readme_axioms.py
```

## 3. AST Zero-Float Independent Python Oracle & Live Tamper Rejection

```bash
# 5. Independently verify all 4 pillars using exact integer arithmetic only,
#    audit all Lean proof files for forbidden constructs (sorry/admit/native_decide/axiom),
#    and verify live Lean 4.36.0 kernel rejection of a false theorem (1 = 2).
python3 scripts/verify_wave9.py
```

## 4. Cryptographic Manifest Verification

```bash
# 6. Verify strict-LF SHA-256 checksums for all tracked source, paper, and evidence artifacts
sha256sum -c CHECKSUMS.sha256
```

## 5. Optional LaTeX Monograph Compilation

```bash
cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates
```
