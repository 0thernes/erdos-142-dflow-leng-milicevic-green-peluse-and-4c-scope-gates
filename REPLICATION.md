# Independent Replication Guide

## Prerequisites

- **Lean 4:** `leanprover/lean4:v4.36.0` (managed automatically via `elan` from `lean-toolchain`; **zero Mathlib download required**, full clean build takes ~20 seconds and < 15 MB disk).
- **Python:** Python 3.10+ (standard library only; zero `pip` packages).
- **LaTeX (optional, to rebuild the PDF):** Tectonic (`tectonic -X compile`) or TeX Live (`pdflatex` + `bibtex`).

## Step-by-Step Replay

```bash
# 1. Build all 24 Lean 4.36.0 targets (autoImplicit = false, warningAsError = true)
lake build

# 2. Reproduce exact #print axioms output (must match audit_artifacts/verify_axioms_output.txt)
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 3. Run independent fresh kernel typechecker on exported modules
lake env leanchecker --fresh Wave9Crowns
lake env leanchecker --fresh Solution

# 4. Typecheck isolated Palomar specification targets (only 6 intentional sorry warnings)
lake env lean -DwarningAsError=false Challenge.lean

# 5. Run AST-audited zero-float Python oracle + live Lean negative tamper checks
python3 scripts/verify_wave9_crowns.py --with-lean

# 6. Verify README verbatim axiom block matches audit_artifacts/verify_axioms_output.txt
python3 scripts/check_readme_axioms.py

# 7. Verify cryptographic SHA-256 manifest
sha256sum -c CHECKSUMS.sha256
```

## Rebuilding the Monograph PDF from Source

```bash
cd paper
mkdir -p build
tectonic -X compile main.tex --outdir build --keep-intermediates
```
