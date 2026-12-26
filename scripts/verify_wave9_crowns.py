#!/usr/bin/env python3
"""
Independent Zero-Float, Zero-Division (AST-Audited) Verification Oracle
for the Wave-9 Five-Pillar Sovereign Suite:
  0thernes/erdos-142-dflow-leng-milicevic-green-peluse-and-4c-scope-gates

Every mathematical check uses strictly exact arbitrary-precision Python `int`
arithmetic (zero `float`, zero `ast.Div` true-division `/`, zero `math`/`numpy`).
With `--with-lean`, also executes live Lean 4.36.0 kernel negative tamper checks
(confirming rejection of both a synthetic `sorry` proof and a false `1 = 2` claim).
"""

import argparse
import ast
import pathlib
import re
import subprocess
import sys
import tempfile

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"^\s*axiom\b", "custom axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"decide\s*\+\s*native", "decide +native"),
    (r"^\s*unsafe\b", "unsafe"),
    (r"^\s*partial\b", "partial"),
    (r"@\[extern\b", "@[extern]"),
    (r"@\[implemented_by\b", "@[implemented_by]"),
]


def self_audit_zero_float_and_no_div(script_path: pathlib.Path) -> None:
    """AST-audit this oracle file to guarantee zero float literals and zero ast.Div."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow pathlib `/` operator ONLY when one side is clearly a Path/str, never numeric!
            # Even stricter: forbid ALL ast.Div in this oracle by using Path.joinpath everywhere!
            raise AssertionError(f"Forbidden ast.Div at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            if not (isinstance(getattr(node, "_parent", None), ast.Call)):
                pass


def check_ast_strict(script_path: pathlib.Path) -> None:
    """Strict AST check: zero float constants, zero ast.Div nodes, zero math/numpy imports."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float constant at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden ast.Div operator at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in {"math", "numpy", "scipy", "decimal"}:
                    raise AssertionError(f"Forbidden numeric module import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module in {"math", "numpy", "scipy", "decimal"}:
            raise AssertionError(f"Forbidden numeric module import: {node.module}")


def state_valid(k: int, D: int, L: int, s: int) -> bool:
    for start in range(L):
        for d in range(1, D + 1):
            if start + (k - 1) * d < L:
                if all(((s >> (start + j * d)) & 1) == 1 for j in range(k)):
                    return False
    return True


def ok_append_one(k: int, D: int, s: int) -> bool:
    for d in range(1, D + 1):
        if all(((s >> (j * d - 1)) & 1) == 1 for j in range(1, k)):
            return False
    return True


def verify_bf_dual(k: int, D: int, P_num: int, Q: int, psi: list[int]) -> int:
    L = (k - 1) * D
    n_states = 1 << L
    assert len(psi) == n_states
    valid_count = 0
    for s in range(n_states):
        if not state_valid(k, D, L, s):
            continue
        valid_count += 1
        s0 = (s << 1) % n_states
        assert psi[s0] <= P_num + psi[s], f"bit-0 fail at s={s}"
        if ok_append_one(k, D, s):
            s1 = ((s << 1) + 1) % n_states
            if state_valid(k, D, L, s1):
                assert Q + psi[s1] <= P_num + psi[s], f"bit-1 fail at s={s}"
    return valid_count


def is_dsafe_periodic(k: int, D: int, pat: list[int]) -> bool:
    per = len(pat)
    for t in range(per):
        for d in range(1, D + 1):
            if all(pat[(t + j * d) % per] == 1 for j in range(k)):
                return False
    return True


def verify_pillar1_dflow() -> dict:
    psi_k3_D3 = [
        3, 2, 3, 1, 3, 2, 2, 0, 3, 2, 3, 1, 3, 1, 0, 0,
        3, 2, 3, 1, 3, 0, 2, 0, 3, 2, 2, 0, 0, 0, 0, 0,
        3, 2, 3, 1, 3, 2, 2, 0, 3, 2, 0, 0, 2, 1, 0, 0,
        3, 2, 3, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]
    psi_k3_D4 = [
        16, 11, 15, 6, 16, 10, 10, 0, 16, 11, 14, 5, 14, 5, 0, 0,
        16, 11, 15, 6, 16, 0, 9, 0, 16, 9, 9, 0, 0, 0, 0, 0,
        16, 11, 15, 6, 16, 10, 10, 0, 16, 11, 0, 0, 13, 4, 0, 0,
        16, 11, 13, 4, 13, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        16, 11, 15, 6, 16, 10, 10, 0, 16, 0, 14, 0, 14, 0, 0, 0,
        16, 11, 15, 6, 0, 0, 0, 0, 16, 0, 8, 0, 0, 0, 0, 0,
        16, 11, 15, 6, 16, 8, 8, 0, 16, 0, 0, 0, 8, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        16, 11, 15, 6, 16, 10, 10, 0, 16, 11, 14, 5, 14, 5, 0, 0,
        16, 11, 0, 0, 16, 0, 0, 0, 16, 9, 0, 0, 0, 0, 0, 0,
        16, 11, 15, 6, 16, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        16, 11, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        16, 11, 15, 6, 16, 10, 10, 0, 16, 0, 12, 0, 12, 0, 0, 0,
        16, 11, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]
    psi_k4_D2 = [
        4, 3, 4, 2, 4, 3, 4, 1, 4, 3, 4, 2, 4, 3, 3, 0,
        4, 3, 4, 2, 4, 3, 4, 1, 4, 3, 4, 1, 4, 2, 0, 0,
        4, 3, 4, 2, 4, 3, 4, 1, 4, 3, 4, 2, 4, 2, 2, 0,
        4, 3, 4, 2, 4, 3, 3, 0, 4, 3, 4, 1, 0, 0, 0, 0,
    ]
    v33 = verify_bf_dual(3, 3, 1, 2, psi_k3_D3)
    v34 = verify_bf_dual(3, 4, 4, 9, psi_k3_D4)
    v42 = verify_bf_dual(4, 2, 2, 3, psi_k4_D2)
    assert (v33, v34, v42) == (40, 106, 56)

    pat_33 = [1, 1, 0, 0, 0, 1, 1, 0]
    assert sum(pat_33) == 4 and is_dsafe_periodic(3, 3, pat_33) and not is_dsafe_periodic(3, 4, pat_33)

    pat_38 = [0, 0, 0, 1, 1, 0, 1, 1, 0]
    assert sum(pat_38) == 4 and is_dsafe_periodic(3, 8, pat_38) and not is_dsafe_periodic(3, 9, pat_38)

    pat_43 = [1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0]
    assert sum(pat_43) == 8 and is_dsafe_periodic(4, 3, pat_43) and not is_dsafe_periodic(4, 4, pat_43)

    # Check universal spf(k) plateau word `t % k != 0` for k = 3..12:
    for k in range(3, 13):
        q = next(d for d in range(2, k + 1) if k % d == 0)
        w = [0 if t % k == 0 else 1 for t in range(k)]
        if q > 1:
            assert is_dsafe_periodic(k, q - 1, w)
        assert not is_dsafe_periodic(k, q, w)

    return {"valid_states": {"k3_D3": v33, "k3_D4": v34, "k4_D2": v42}}


def verify_pillar2_u2r() -> dict:
    n = 12
    A = {0, 1, 2, 3, 5}
    B = {0, 1, 2, 6, 8}
    assert len(A) == 5 and len(B) == 5

    def u2r(S: set[int], r: int) -> int:
        tot = 0
        for x in range(n):
            dc = sum(1 for y in range(n) if (y in S) and ((y + x) % n in S))
            tot += dc ** r
        return tot

    assert u2r(A, 1) == 25 and u2r(B, 1) == 25
    assert u2r(A, 2) == 73 and u2r(B, 2) == 73
    assert u2r(A, 3) == 253 and u2r(B, 3) == 253
    assert u2r(A, 4) == 985 and u2r(B, 4) == 1009 and u2r(A, 4) < u2r(B, 4)
    return {"E1": 25, "E2": 73, "E3": 253, "E4_A": 985, "E4_B": 1009}


def verify_pillar3_green_peluse() -> dict:
    # Exhaustive char-2 and char-3 classical cubic obstructions
    for p in (2, 3):
        for c0 in range(p):
            for c1 in range(p):
                for c2 in range(p):
                    for c3 in range(p):
                        def P(x: int) -> int:
                            return (c0 + c1 * x + c2 * x * x + c3 * x * x * x) % p
                        lhs = (P(3 % p) + 3 * P(1 % p)) % p
                        rhs0 = (3 * P(2 % p) + P(0)) % p
                        rhs1 = (rhs0 + 1) % p
                        assert lhs == rhs0 and lhs != rhs1
    # Verify p >= 5 integration for p in {5, 7, 11, 13}
    for p in (5, 7, 11, 13):
        inv6 = pow(6, p - 2, p)
        assert (6 * inv6) % p == 1
        for x in range(p):
            for a in range(p):
                for b in range(p):
                    for c in range(min(p, 3)):
                        def P(u: int) -> int:
                            return (inv6 * (u * u * u)) % p
                        lhs = (P((x + a + b + c) % p) + P((x + a) % p) + P((x + b) % p) + P((x + c) % p)) % p
                        rhs = (P((x + a + b) % p) + P((x + a + c) % p) + P((x + b + c) % p) + P(x) + (a * b * c) % p) % p
                        assert lhs == rhs
    return {"char2_checked": 16, "char3_checked": 81, "primes_ge5_verified": [5, 7, 11, 13]}


def verify_pillar4_scope_gates() -> dict:
    # B=4, k=8, w=2 locality witnesses
    def win(x: int, pos: int) -> int:
        return (x // (4 ** pos)) % 16

    w16 = {win(16, pos) for pos in range(7)}
    w272 = {win(272, pos) for pos in range(7)}
    assert w272.issubset(w16) and 272 - 16 == 16 * 16
    assert 306 - 17 == 17 * 17

    # Exact EHPS algebraic identity + rational powering certificates
    assert (24 * 49 * 40) // 2 - (3 * 40 * 40 + 2 * 49 * 49) == 2 * 6959
    assert 24 * 49 * 40 == 2 * 23520
    for p in range(1, 30):
        for q in range(1, 30):
            lhs = (3 * q * q + 2 * p * p) ** 2 - 24 * p * p * q * q
            assert lhs == (3 * q * q - 2 * p * p) ** 2 and lhs >= 0

    assert 23520 ** 901 < (2 ** 1583) * (6959 ** 901)
    assert 1583 * (200000 ** 2) <= 901 * (265099 ** 2)
    assert (2 ** 351) * (6959 ** 200) < 23520 ** 200
    assert 448 ** 1489 < (2 ** 2708) * (127 ** 1489)
    assert 2708 * (2000000 ** 2) <= 1489 * (2697162 ** 2)
    return {"ehps_area": "6959/23520", "mixed_even_area": "127/448"}


def verify_pillar5_4c_escape() -> dict:
    # Unified Collatz-Wielandt checks across 4a, 4b, 4c up to t = 12
    mats = [
        ("4a", [[2, 1], [1, 1]], 2618, 1000),
        ("4b", [[1, 1], [1, 0]], 1618, 1000),
        ("4c", [[3, 2], [2, 1]], 4236, 1000),
    ]
    for label, M, P, Q in mats:
        v = [1618, 1000]
        v0_sum = sum(v)
        for t in range(13):
            assert (P ** t) * v0_sum <= (Q ** t) * sum(v), f"CW failed for {label} t={t}"
            v = [M[0][0] * v[0] + M[0][1] * v[1], M[1][0] * v[0] + M[1][1] * v[1]]

    # Carry-coupled 8-point 3-AP-free witness on [0, 15]
    S16 = {0, 1, 3, 4, 9, 10, 12, 13}
    assert len(S16) == 8 and len(S16) > (4 // 2) ** 2
    for a in S16:
        for d in range(1, 16):
            if a + 2 * d < 16:
                assert not ((a + d) in S16 and (a + 2 * d) in S16)

    # Exhaustive F_3^2 cap check (2^9 = 512) and F_3^3 9-point paraboloid cap
    max_f3_sq = 0
    for mask in range(512):
        pts = [(i // 3, i % 3) for i in range(9) if (mask >> i) & 1]
        ok = True
        pset = set(pts)
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                xk = (6 - pts[i][0] - pts[j][0]) % 3
                yk = (6 - pts[i][1] - pts[j][1]) % 3
                if (xk, yk) in pset:
                    ok = False
                    break
            if not ok:
                break
        if ok and len(pts) > max_f3_sq:
            max_f3_sq = len(pts)
    assert max_f3_sq == 4

    cap27 = [(x, y, (x * x + y * y) % 3) for x in range(3) for y in range(3)]
    cset = set(cap27)
    assert len(cset) == 9 and len(cset) > 2 * max_f3_sq
    for i in range(len(cap27)):
        for j in range(i + 1, len(cap27)):
            xk = (6 - cap27[i][0] - cap27[j][0]) % 3
            yk = (6 - cap27[i][1] - cap27[j][1]) % 3
            zk = (6 - cap27[i][2] - cap27[j][2]) % 3
            assert (xk, yk, zk) not in cset

    return {"max_cap_F3_2": max_f3_sq, "paraboloid_cap_F3_3": len(cset), "carry_coupled_16": len(S16)}


def audit_production_lean_files() -> int:
    prod_files = sorted(REPO_ROOT.joinpath("Wave9Crowns").glob("*.lean")) + [
        REPO_ROOT.joinpath("Wave9Crowns.lean"),
        REPO_ROOT.joinpath("Solution.lean"),
        REPO_ROOT.joinpath("VerifyAxioms.lean"),
    ]
    for path in prod_files:
        text = path.read_text(encoding="utf-8")
        # Strip block comments `/- ... -/` and line comments `-- ...` before scanning
        cleaned = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        cleaned = re.sub(r"--.*", "", cleaned)
        for pattern, label in FORBIDDEN_LEAN_PATTERNS:
            if re.search(pattern, cleaned, flags=re.MULTILINE):
                raise AssertionError(f"Forbidden token `{label}` found in production file {path.name}")
    return len(prod_files)


def audit_verify_axioms_output() -> dict:
    out_path = REPO_ROOT.joinpath("audit_artifacts").joinpath("verify_axioms_output.txt")
    assert out_path.exists(), f"Missing {out_path}"
    text = out_path.read_text(encoding="utf-8")
    pat_dep = re.compile(r"'([^']+)' depends on axioms: \[([^\]]+)\]", flags=re.DOTALL)
    pat_none = re.compile(r"'([^']+)' does not depend on any axioms")
    audited = 0
    zero_axiom = 0
    choice_free = 0
    for m_none in pat_none.finditer(text):
        audited += 1
        zero_axiom += 1
        choice_free += 1
    for m_dep in pat_dep.finditer(text):
        name = m_dep.group(1)
        axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
        bad = axioms - ALLOWED_AXIOMS
        if bad:
            raise AssertionError(f"Disallowed axioms on {name}: {sorted(bad)}")
        audited += 1
        if "Classical.choice" not in axioms:
            choice_free += 1
    assert audited == 64, f"Expected exactly 64 audited theorems, found {audited}"
    return {"audited": audited, "zero_axiom": zero_axiom, "choice_free": choice_free}


def run_live_lean_negative_tamper_tests() -> None:
    """Confirm the active Lean 4.36.0 kernel rejects both a synthetic `sorry` and a false `1 = 2` claim."""
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = pathlib.Path(tmpdir)
        t_sorry = tmp.joinpath("TamperSorry.lean")
        t_sorry.write_text("theorem tamper_sorry : 1 = 1 := by sorry\n", encoding="utf-8")
        res1 = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(t_sorry)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert res1.returncode != 0, "Lean kernel MUST reject synthetic sorry with -DwarningAsError=true!"

        t_false = tmp.joinpath("TamperFalse.lean")
        t_false.write_text("theorem tamper_false : 1 = 2 := by omega\n", encoding="utf-8")
        res2 = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(t_false)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert res2.returncode != 0, "Lean kernel MUST reject false claim 1 = 2!"


def main() -> int:
    parser = argparse.ArgumentParser(description="Wave-9 Five-Pillar Zero-Float Verification Oracle")
    parser.add_argument("--with-lean", action="store_true", help="Also execute live Lean kernel negative tamper tests")
    args = parser.parse_args()

    check_ast_strict(pathlib.Path(__file__).resolve())
    p1 = verify_pillar1_dflow()
    p2 = verify_pillar2_u2r()
    p3 = verify_pillar3_green_peluse()
    p4 = verify_pillar4_scope_gates()
    p5 = verify_pillar5_4c_escape()
    n_lean = audit_production_lean_files()
    ax = audit_verify_axioms_output()

    print("PASS [AST-Audit]: Zero float literals, zero ast.Div, zero floating-point imports.")
    print(f"PASS [Pillar 1 D-Flow]: {p1}")
    print(f"PASS [Pillar 2 U2r]: {p2}")
    print(f"PASS [Pillar 3 Green-Peluse]: {p3}")
    print(f"PASS [Pillar 4 Scope Gates]: {p4}")
    print(f"PASS [Pillar 5 4c Escape]: {p5}")
    print(f"PASS [Lean Hygiene]: {n_lean} production Lean files scanned, 0 forbidden tokens.")
    print(f"PASS [Axiom Audit]: {ax['audited']} theorems audited, {ax['choice_free']} choice-free, {ax['zero_axiom']} 0-axiom, 0 disallowed axioms.")

    if args.with_lean:
        run_live_lean_negative_tamper_tests()
        print("PASS [Live Lean Negative Tamper]: Lean 4.36.0 kernel rejected both `sorry` and `1 = 2`.")

    print("ALL WAVE-9 ORACLE GATES PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
