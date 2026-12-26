# Claims Ledger & Epistemic Classification (`CLAIMS.md`)

- **Repository:** `0thernes/erdos-142-allpower-crt-r4-k4d5-c2z7-and-nonabelian-3ap` (`Wave9Sovereign`)
- **Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA
- **Peer-Review Status:** Not peer reviewed.
- **Open Parent Problem Status:** Erdős Problem #142 (\$10,000) remains **OPEN** worldwide (`0 / 1,900` grand Mega-Atlas open problems retired).

---

## Epistemic Classification Legend

- **Class A (`OPEN_QUESTION_ANSWERED`):** Answers an open finite extremal or explicit classification question from the literature.
- **Class B (`NEW_THEOREM`):** New structural theorem, quantitative record, or exact classification discovered and machine-checked in this campaign.
- **Class E (`KNOWN_RESULT_FORMALIZED`):** Classical result newly mechanized without Mathlib as supporting infrastructure.

---

## Master Claims Table

| ID | Pillar | Class | Mathematical Statement | Lean Declaration (`Wave9Sovereign`) | Palomar Target |
|---|---|---|---|---|---|
| `W9-1` | Pillar 1 | **B** (`NEW_THEOREM`) | **All-Power (`r ≥ 2`) Ranked CRT Lower-Bound Engine:** Rank reversal, coprime CRT gluing with additive height, `r`-th-power word concatenation, unified prime-power (`p^e`, `1 ≤ e ≤ r`) & semiprime free-digit lifts, and tiny-vector scaled all-`N` amplification (zero `Real`). | `AllPowerSarkozyCRT.tiny_vector_crt_amplification`, `prime_power_chain_free_digit_lift_pow`, `semiprime_set_free_digit_lift_pow` | `C1`, `C3`, `C4` |
| `W9-2` | Pillar 1 | **B** (`NEW_THEOREM`) | **World-First All-`N` Fourth-Power Lower-Bound Record (`α₄ ≥ 109/120 = 0.908333... > 0.9081031`):** 8 coprime moduli `(16, 5, 13, 29, 37, 53, 61, 109)` yield `∃ Q > 0, ∀ N ≥ 1, ∃ T ⊆ [0, N)` 4th-power-difference-free with `N^109 ≤ (Q · |T|)^120`, strictly surpassing the optimal undirected single-prime Ruzsa bound (`p = 17`, `0.9081031...`). | `AllPowerSarkozyCRT.fourth_power_crt_allN_109_120`, `fourth_power_109_120_beats_best_prime_ruzsa_p17` | `C1`, `C2` |
| `W9-3` | Pillar 1 | **B** (`NEW_THEOREM`) | **All-`N` Sixth-Power (`α₆ ≥ 18/19 = 0.947368...`) & Semiprime Cubic (`m = 91`, `α₃ ≥ 137/159 = 0.861635...`) Bounds:** 10-modulus coprime ranked CRT for `r = 6` and squarefree composite `91 = 7 · 13` (`|S| = 14`, `h = 1`) for `r = 3`. | `AllPowerSarkozyCRT.sixth_power_crt_allN_18_19`, `cubic_composite_91_allN_137_159` | `C3`, `C4` |
| `W9-4` | Pillar 1 | **B / E** | **Universal Fermat-Prime Oriented Chain Theorem:** For every prime `p = r + 1` (`r ≥ 2`), Fermat's Little Theorem produces an ascending `r`-th-power chain of length `r` modulo `p`, lifting to a `RankedPowAlphabet r (p^r)` of size `p^(r-1) · r` and height `r`. | `AllPowerSarkozyCRT.fermat_prime_oriented_chain` | `C5` |
| `W9-5` | Pillar 2 | **B** (`NEW_THEOREM`) | **Universal All-`k` Rolling-Window Karp Potential Dual & World-First All-`N` Linear Bound `7 · r₄(N) ≤ 4N + 16`:** Self-inductive 12,903-state `k = 4, D = 5` Karp potential (`h(0) = 16`, `osc = 16`, verified over all `32,768` 15-bit states in pure kernel) strictly sharpens `29 · r₄(N) ≤ 17N + 29` (`4/7 = 0.571429 < 0.586207 = 17/29`, `16 < 29`) and matches period-7 witness `0111010` (`d = 1..6`), proving exact `β₄(5) = β₄(6) = 4/7`. | `DFlowK4D5.karp_dual_implies_rk_allN`, `r4_allN_le_4_div_7_plus_16`, `beta4_D5_D6_exact_4_div_7` | `C6`, `C7` |
| `W9-6` | Pillar 2 | **B** (`NEW_THEOREM`) | **Exact Multi-Step `D`-Flow Plateaus `β₃(4..8) = 4/9` & `β₅(1..4) = 4/5`:** Compact 106-state `k = 3, D = 4` (`9 · r₃(N) ≤ 4N + 16`, period-9 `100001101`) and 16-state `k = 5, D = 1` (`5 · r₅(N) ≤ 4N + 4`, period-5 `10111`) Karp duals. | `DFlowK4D5.beta3_plateau_4_to_8_exact`, `beta5_plateau_1_to_4_exact` | `C7` |
| `W9-7` | Pillar 3 | **A / B** | **Pure-Kernel Exact 2D Corners `c₂(ℤ/7ℤ) = 22`:** Closes the open `c₂(ℤ/7ℤ) ≥ 20` gap with an explicit 22-point witness `[23, 84, 50, 97, 14, 73, 41]` AND a proved-sound `AGL(1, 7)` 5-orbit future-row-lookahead B&B upper bound (`798` nodes, `0 native_decide`). | `CornersExactZ7AndCRT.exact_corners2d_z7` | `C8` |
| `W9-8` | Pillar 3 | **B** (`NEW_THEOREM`) | **Universal All-Dimension Coprime CRT Supermultiplicativity:** For every dimension `d ≥ 1` and coprime `m, n > 1`, `c_d(ℤ/(mn)ℤ) ≥ c_d(ℤ/mℤ) · c_d(ℤ/nℤ)`, yielding pure-kernel corollaries `c₂(ℤ/21ℤ) ≥ 88` and `c₂(ℤ/35ℤ) ≥ 220`. | `CornersExactZ7AndCRT.corners_crt_supermultiplicative`, `corners2d_crt_corollaries` | `C9` |
| `W9-9` | Pillar 4 | **B** (`NEW_THEOREM`) | **Zero-Mathlib Lagrange Order Theorem & Universal Odd-Order 3-AP Equivalence:** In every finite group `G` of odd order `n`, `x^n = e` and `x^2 = y^2 → x = y`, hence `SS3APFree G A ↔ EqNe3APFree G A` unconditionally. | `NonAbelianThreeWayChasm.finGroup_pow_order_eq_e`, `odd_order_ss_iff_eqne` | `C10` |
| `W9-10` | Pillar 4 | **B** (`NEW_THEOREM`) | **Infinite All-`m ≥ 3` Dihedral Three-Way Non-Abelian 3-AP Chasm:** On every `D_{2m}` (`m ≥ 3`), simultaneously (i) `r₃^SS(D_{2m}) ≤ 1 + r₃(ℤ/mℤ)` (`o(m)`), (ii) `r₃^prog(D_{2m}) = 2 · r₃(ℤ/mℤ)` (exact equality), and (iii) `r₃^eq≠(D_{2m}) ≥ m + 1 > |D_{2m}|/2` (`≥ m + 2` for all even `m ≥ 4`, permanent linear density `> 1/2`). | `NonAbelianThreeWayChasm.dihedral_ss_le_one_plus_r3_zm`, `dihedral_prog_iff_two_slices`, `dihedral_eqne_ge_m_plus_one`, `dihedral_even_eqne_ge_m_plus_two` | `C11` |
| `W9-11` | Pillar 4 | **B** (`NEW_THEOREM`) | **13-Group Non-Abelian 3-Way Classification (`|G| = 6..21`):** 39 kernel-checked witnesses across `D₆..D₁₈, Q₈, Q₁₂, Q₁₆, SD₁₆, M₁₆, F₂₁` (including odd-order collapse `F₂₁: 7 = 7 = 7`), plus pure-kernel exact equalities on `D₆(2,4,4), D₈(2,4,6), Q₈(2,4,6)` and exact `r₃^prog(D₆..D₁₈) = (4,4,4,8,6,8,8)`. | `NonAbelianThreeWayChasm.nonabelian_13_groups_witnesses`, `dihedral_prog_exact_D6_to_D18`, `exact_order_6_and_8_three_way` | `C12` |
