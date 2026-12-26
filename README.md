# Wave-9 Sovereign: All-Power Ranked CRT (`α₄ ≥ 109/120`, `α₆ ≥ 18/19`, `α₃ ≥ 137/159`), Exact `k=4, D=5` Karp Dual (`7·r₄(N) ≤ 4N + 16`), Exact `c₂(ℤ/7ℤ) = 22`, and the Infinite Non-Abelian Three-Way 3-AP Chasm in Zero-Mathlib Lean 4.36.0

[![Wave-9 Sovereign CI](https://github.com/0thernes/erdos-142-allpower-crt-r4-k4d5-c2z7-and-nonabelian-3ap/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-allpower-crt-r4-k4d5-c2z7-and-nonabelian-3ap/actions/workflows/ci.yml)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--8168--9648-A6CE39.svg)](https://orcid.org/0009-0006-8168-9648)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Zero--Mathlib-2ea44f.svg)](lean-toolchain)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/Docs-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)

- **Author:** Alexander Stephen Donahue (`Alexander S. Donahue`) — Independent Researcher, Spokane, WA, USA
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Web:** [0thernes.art](https://0thernes.art)
- **Frozen Paper:** [`dist/Donahue_2026_Wave9_AllPowerCRT_R4_K4D5_C2Z7_NonAbelian3AP.pdf`](dist/Donahue_2026_Wave9_AllPowerCRT_R4_K4D5_C2Z7_NonAbelian3AP.pdf) · [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)

> **Honest Epistemic Scope:** This repository and preprint are **not peer reviewed**. Erdős Problem #142 ($10,000), Erdős Problem #3, the asymptotic decay rates of `r_k(N)` (`k ≥ 3`), the optimal power-difference-free exponents `α_r` (`r ≥ 2`), and the asymptotic corner numbers `c_d(ℤ/Nℤ)` remain **open worldwide** (`0 / 1,900` grand Mega-Atlas open problems retired). See [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), and [`LIMITATIONS.md`](LIMITATIONS.md) for exact machine-checked scopes.

---

## Four Zero-Mathlib Lean 4.36.0 Breakthrough Pillars

| Pillar | Headline Machine-Checked Theorems | Lean Module | Palomar Targets |
| --- | --- | --- | --- |
| **1. All-Power (`r ≥ 2`) Ranked CRT** | Unified prime-power (`p^e`, `1 ≤ e ≤ r`) & semiprime free-digit lifts; universal Fermat-prime oriented chain theorem (`p = r + 1` prime); tiny-vector scaled amplification; unconditional all-`N` bounds **`α₄ ≥ 109/120 = 0.908333... > 0.9081031`** (8 coprime moduli `(16,5,13,29,37,53,61,109)`, strictly beating best single-prime Ruzsa `p = 17`!), **`α₆ ≥ 18/19`** (10 coprime moduli), **`α₃ ≥ 137/159`** (squarefree composite `m = 91 = 7·13`). | [`Wave9Sovereign/AllPowerSarkozyCRT.lean`](Wave9Sovereign/AllPowerSarkozyCRT.lean) | `C1`–`C5` |
| **2. All-`k` Karp Potential Duality & `7·r₄(N) ≤ 4N + 16`** | Universal rolling-window Karp potential dual engine (`karp_dual_implies_rk_allN`); **world-first unconditional all-`N` linear bound `7 · r₄(N) ≤ 4N + 16`** (`12,903` valid states across `32,768` 15-bit windows, `h(0) = 16`, strictly improving `29·r₄(N) ≤ 17N + 29` in both slope and constant); exact plateaus **`β₄(5) = β₄(6) = 4/7`**, **`β₃(4..8) = 4/9`** (`9·r₃(N) ≤ 4N + 16`), **`β₅(1..4) = 4/5`** (`5·r₅(N) ≤ 4N + 4`). | [`Wave9Sovereign/DFlowK4D5.lean`](Wave9Sovereign/DFlowK4D5.lean) + [`DFlowK4D5Data.lean`](Wave9Sovereign/DFlowK4D5Data.lean) | `C6`–`C7` |
| **3. Pure-Kernel Exact `c₂(ℤ/7ℤ) = 22` & All-Dim CRT** | Universal all-dimension coprime CRT supermultiplicativity `c_d(ℤ/(mn)ℤ) ≥ c_d(ℤ/mℤ) · c_d(ℤ/nℤ)` (`c₂(ℤ/21ℤ) ≥ 88`, `c₂(ℤ/35ℤ) ≥ 220`); **pure-kernel exact `c₂(ℤ/7ℤ) = 22`** (22-pt witness `[23, 84, 50, 97, 14, 73, 41]` + proved-sound `AGL(1,7)` 5-orbit future-row-lookahead B&B upper bound visiting `798` nodes, `0 native_decide`). | [`Wave9Sovereign/CornersExactZ7AndCRT.lean`](Wave9Sovereign/CornersExactZ7AndCRT.lean) | `C8`–`C9` |
| **4. Non-Abelian Three-Way 3-AP Chasm & Odd-Order Collapse** | Zero-Mathlib Lagrange power theorem (`x^|G| = e`) → universal odd-order squaring injectivity & **`SS3APFree ↔ EqNe3APFree`**; infinite all-`m ≥ 3` dihedral 3-way chasm on `D_{2m}` (`r₃^SS ≤ 1 + r₃(ℤ/mℤ)`, exact **`r₃^prog = 2·r₃(ℤ/mℤ)`**, linear **`r₃^{eq≠} ≥ m + 1`** and `≥ m + 2` for even `m ≥ 4`); 13-group classification across orders `6..21` (`39` kernel-checked witnesses, exact order-6/8 3-way bounds, exact `r₃^prog(D₆..D₁₈)`, odd-order collapse `F₂₁: 7 = 7 = 7`). | [`Wave9Sovereign/NonAbelianThreeWayChasm.lean`](Wave9Sovereign/NonAbelianThreeWayChasm.lean) | `C10`–`C12` |

---

## Independent Verification & Reproduction

Every proof module uses **zero Mathlib**, `autoImplicit = false`, `warningAsError = true`, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero `maxHeartbeats`/`maxRecDepth` overrides**, and **zero custom axioms**:

```bash
# 1. Build full zero-Mathlib Lean 4.36.0 proof suite + Palomar discharger
lake build Wave9Sovereign Solution VerifyAxioms
lake env lean -DwarningAsError=false Challenge.lean

# 2. Fresh independent kernel replay (leanchecker --fresh)
lake env leanchecker --fresh Wave9Sovereign
lake env leanchecker --fresh Solution

# 3. Live #print axioms audit & README verbatim parity check
lake env lean VerifyAxioms.lean
python3 scripts/check_readme_axioms.py

# 4. AST-audited zero-float, zero-ast.Div independent Python oracle + live negative kernel tamper test
python3 scripts/verify_wave9.py

# 5. Cryptographic SHA-256 manifest verification
sha256sum -c CHECKSUMS.sha256
```

---

## Verbatim `#print axioms` Output (`VerifyAxioms.lean`)

Automatically drift-checked against [`evidence/verify_axioms_output.txt`](evidence/verify_axioms_output.txt) in CI by [`scripts/check_readme_axioms.py`](scripts/check_readme_axioms.py):

<!-- VERIFY_AXIOMS:START -->
```text
'Wave9Sovereign.dvd_of_pow_dvd_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.exp_beats_const_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.reverse_rank_powdiff_free' depends on axioms: [propext, Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.crt_glue_ranked_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.ranked_pow_word_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.amplify_to_every_N_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.prime_power_chain_free_digit_lift_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.semiprime_set_free_digit_lift_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.fermat_prime_oriented_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.tiny_vector_crt_amplification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.fourth_power_crt_allN_109_120' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.fourth_power_109_120_beats_best_prime_ruzsa_p17' does not depend on any axioms
'Wave9Sovereign.AllPowerSarkozyCRT.sixth_power_crt_allN_18_19' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.AllPowerSarkozyCRT.cubic_composite_91_allN_137_159' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.DFlowK4D5.karp_dual_implies_rk_allN' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.DFlowK4D5.r4_allN_le_4_div_7_plus_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.DFlowK4D5.beta4_D5_D6_exact_4_div_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.DFlowK4D5.r3_allN_le_4_div_9_plus_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.DFlowK4D5.beta3_plateau_4_to_8_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.DFlowK4D5.r5_allN_le_4_div_5_plus_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.DFlowK4D5.beta5_plateau_1_to_4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.CornersExactZ7AndCRT.corners_crt_supermultiplicative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.CornersExactZ7AndCRT.corners2d_z7_ge_22' does not depend on any axioms
'Wave9Sovereign.CornersExactZ7AndCRT.corners2d_z7_le_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.CornersExactZ7AndCRT.exact_corners2d_z7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.CornersExactZ7AndCRT.corners2d_crt_corollaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.finGroup_pow_order_eq_e' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.odd_order_sq_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.odd_order_ss_iff_eqne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_ss_le_one_plus_r3_zm' depends on axioms: [propext, Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_prog_iff_two_slices' depends on axioms: [propext, Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_eqne_ge_m_plus_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_even_eqne_ge_m_plus_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.nonabelian_13_groups_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_prog_exact_D6_to_D18' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.dihedral_ss_upper_bounds_D6_to_D18' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonAbelianThreeWayChasm.exact_order_6_and_8_three_way' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonVacuityAndControls.control_p1_not_pow4_free_01' depends on axioms: [propext]
'Wave9Sovereign.NonVacuityAndControls.control_p1_fermat_chain_r4_p5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.NonVacuityAndControls.control_p2_all_true_not_4ap_free' does not depend on any axioms
'Wave9Sovereign.NonVacuityAndControls.control_p2_beats_17_over_29' does not depend on any axioms
'Wave9Sovereign.NonVacuityAndControls.control_p3_full_grid_not_corner_free' does not depend on any axioms
'Wave9Sovereign.NonVacuityAndControls.control_p4_sq_not_injective_D6_Q8' depends on axioms: [propext, Quot.sound]
'Wave9Sovereign.NonVacuityAndControls.control_p4_strict_three_way_separation_D8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Sovereign.Solution.C1_fourth_power_crt_allN_109_120' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C2_fourth_power_beats_prime_ruzsa_p17' does not depend on any axioms
'Wave9Sovereign.Solution.C3_sixth_power_crt_allN_18_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C4_cubic_composite_91_allN_137_159' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C5_fermat_prime_oriented_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C6_r4_allN_le_4_div_7_plus_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C7_dflow_exact_plateaus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C8_exact_corners2d_z7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C9_corners_crt_supermultiplicative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C10_odd_order_ss_iff_eqne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C11_dihedral_three_way_chasm_all_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Sovereign.Solution.C12_nonabelian_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- VERIFY_AXIOMS:END -->

---

## AI Assistance Disclosure (CRediT)

Alexander Stephen Donahue directed problem selection, verification standards, statement auditing, and publication integrity, using AI research and formalization assistants (Google Antigravity / Gemini) to aid computational certificate discovery, Lean 4 proof engineering, and LaTeX drafting. Every theorem claimed as formally verified is independently checked by the Lean 4.36.0 kernel and `leanchecker --fresh`.
