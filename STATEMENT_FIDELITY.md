# Statement Fidelity & Anti-Vacuity Audit (`STATEMENT_FIDELITY.md`)

- **Repository:** `0thernes/erdos-142-allpower-crt-r4-k4d5-c2z7-and-nonabelian-3ap` (`Wave9Sovereign`)
- **Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA
- **Lean Version & Options:** `leanprover/lean4:v4.36.0`, zero Mathlib, `autoImplicit = false`, `warningAsError = true`.

---

## Line-by-Line Statement Fidelity Table

Every Palomar challenge specification (`Challenge.lean`) and headline theorem in `Wave9Sovereign` maps directly to its literal mathematical definition without silent weakening:

| Target | Mathematical Statement | Lean Signature Fidelity Check | Any Narrower Scope / Notes |
|---|---|---|---|
| `C1` (`fourth_power_crt_allN_109_120`) | $\exists Q > 0,\ \forall N \ge 1,\ \exists T \subseteq [0, N)$ duplicate-free with no $x + t^4 = y$ ($t > 0$) and $N^{109} \le (Q |T|)^{120}$ ($\alpha_4 \ge 109/120$). | Exact literal `List Nat` subset of `[0, N)`, `T.Nodup`, `PowDiffFree 4 T` (`∀ x y ∈ T, ∀ t > 0, x + t^4 ≠ y`), exact pure-`Nat` powering inequality (no `Real` rounding). | Holds unconditionally for ALL $N \ge 1$ (no hidden $N \ge N_0$ threshold). |
| `C2` (`fourth_power_109_120_beats_best_prime_ruzsa_p17`) | $(17^3 \cdot 6)^{120} < (17^4)^{109}$, certifying $109/120 > \log(17^3 \cdot 6)/\log(17^4) \approx 0.9081031$. | Exact `Nat` inequality proved by `decide`. | Comparison against optimal single-prime Ruzsa $r=4$ modulus $p=17$ ($\alpha_{\mathrm{Ruzsa}}(17) = \log(29478)/\log(83521)$). |
| `C3` (`sixth_power_crt_allN_18_19`) | $\exists Q > 0,\ \forall N \ge 1,\ \exists T \subseteq [0, N)$ 6th-power-difference-free with $N^{18} \le (Q |T|)^{19}$ ($\alpha_6 \ge 18/19$). | Exact `PowDiffFree 6 T`, unconditional for all $N \ge 1$. | Uses 10 pairwise-coprime prime-power moduli `(7, 9, 8, 31, 19, 43, 67, 79, 127, 103)`. |
| `C4` (`cubic_composite_91_allN_137_159`) | $\forall N \ge 1,\ \exists T \subseteq [0, N)$ cube-difference-free with $N^{137} \le (115934 |T|)^{159}$ ($\alpha_3 \ge 137/159$). | Exact explicit constant $Q = 91^2 \cdot 14 = 115934$, `PowDiffFree 3 T`. | Uses undirected cube-free residue set mod squarefree `91 = 7 * 13` (height `1`). |
| `C5` (`fermat_prime_oriented_chain`) | For every $r \ge 2$ with $p = r + 1$ prime, there exists a `RankedPowAlphabet r (p^r)` of size $p^{r-1} r$ and height $r$. | Uses zero-Mathlib `IsPrime (r + 1)` and proved Fermat's Little Theorem. | Exact universal statement for all primes $p = r + 1 \ge 3$. |
| `C6` (`r4_allN_le_4_div_7_plus_16`) | For every $N \ge 0$ and every 4-AP-free $A \subseteq [0, N)$, $7 |A| \le 4 N + 16$. | Literal Boolean predicate `A : Nat → Bool`, `IsKAPFree A 4 N` (`¬ ∃ x d, 1 ≤ d ∧ x + 3d < N ∧ ∀ j < 4, A (x + j*d) = true`), exact `cardPrefix A N`. | Unconditional for ALL $N \ge 0$; strictly sharpens $29 r_4(N) \le 17 N + 29$. |
| `C7` (`beta4_D5_D6_exact_4_div_7`, `beta3_plateau_4_to_8_exact`, `beta5_plateau_1_to_4_exact`) | Matching periodic $D$-flow witnesses `wordK4P7` ($4/7$, $d \le 6$), `wordK3P9` ($4/9$, $d \le 8$), `wordK5P5` ($4/5$, $d \le 4$) plus matching all-$N$ linear Karp dual upper bounds. | Exact `IsPeriodicDFlowFree` + exact `cardPrefix` + exact all-$N$ Karp dual inequalities. | Certifies $\beta_4(5)=\beta_4(6)=4/7$, $\beta_3(4..8)=4/9$, $\beta_5(1..4)=4/5$. |
| `C8` (`exact_corners2d_z7`) | $c_2(\mathbb{Z}/7\mathbb{Z}) = 22$: existence of a 22-pt corner-free $A \subseteq (\mathbb{Z}/7\mathbb{Z})^2$ AND $\forall A$, corner-free $\implies |A| \le 22$. | Literal `CornerFree2D 7 A` (`∀ x y, ∀ 1 ≤ d < 7, ¬(A x y ∧ A(x+d,y) ∧ A(x,y+d))`) and `card2D 7 A`. | Exact universal quantification over all $2^{49}$ subsets of $(\mathbb{Z}/7\mathbb{Z})^2$ (zero unverified symmetry assumptions!). |
| `C9` (`corners_crt_supermultiplicative`, `corners2d_crt_corollaries`) | For all $d \ge 1$ and coprime $m, n > 1$, $c_d(\mathbb{Z}/(mn)\mathbb{Z}) \ge c_d(\mathbb{Z}/m\mathbb{Z}) c_d(\mathbb{Z}/n\mathbb{Z})$, plus $c_2(\mathbb{Z}/21\mathbb{Z}) \ge 88$, $c_2(\mathbb{Z}/35\mathbb{Z}) \ge 220$. | Explicit injective encodings `HasCornerFreeD d n M`. | Composite corollaries are lower bounds only. |
| `C10` (`odd_order_ss_iff_eqne`) | In every finite group $G$ of odd order $n$, `SS3APFree G A ↔ EqNe3APFree G A`. | Self-contained `FinGroup n` with full group axioms (`mul_assoc`, `e_mul`, `mul_e`, `inv_mul`, `mul_inv`) and proved Lagrange power theorem $x^n = e$. | Universal over ALL finite groups of odd order. |
| `C11` (`dihedral_three_way_chasm_all_m`) | For every $m \ge 3$ on $D_{2m}$: (1) $r_3^{\mathrm{SS}} \le 1 + r_3(\mathbb{Z}/m\mathbb{Z})$, (2) `Prog3APFree ↔ AP3FreeMod rot ∧ AP3FreeMod ref` ($r_3^{\mathrm{prog}} = 2 r_3(\mathbb{Z}/m\mathbb{Z})$), (3) $r_3^{\mathrm{eq}\neq} \ge m + 1$ ($\ge m + 2$ for even $m \ge 4$). | Exact `dihedralGroup m hm : FinGroup (2 * m)` with proved group axioms. | Universal over ALL $m \ge 3$. |
| `C12` (`nonabelian_13_groups_witnesses`, `dihedral_prog_exact_D6_to_D18`, `exact_order_6_and_8_three_way`) | 39 kernel-checked witnesses across all 13 non-abelian groups of orders `6..21` + exact 3-way upper bounds on `D₆, D₈, Q₈` and exact `r₃^prog` on `D₆..D₁₈`. | Explicit verified `FinGroup` structures on `Fin n` for all 13 groups. | Upper bounds for `Q₁₂, Q₁₆, SD₁₆, M₁₆, F₂₁` are verified in our independent Python oracle rather than inside Lean (documented in `LIMITATIONS.md`). |

---

## Anti-Vacuity & Adversarial Controls (`Wave9Sovereign/NonVacuityAndControls.lean`)

1. `control_p1_not_pow4_free_01`: Proves `¬ PowDiffFree 4 [0, 1]` (ruling out vacuous `PowDiffFree`).
2. `control_p1_fermat_chain_r4_p5`: Concrete instantiation of `fermat_prime_oriented_chain` at `r = 4, p = 5` (`|S| = 500, h = 4`).
3. `control_p2_all_true_not_4ap_free`: Proves `¬ IsKAPFree (fun _ => true) 4 4` (ruling out vacuous `IsKAPFree`).
4. `control_p2_beats_17_over_29`: Proves `4 * 29 < 7 * 17 ∧ 16 < 29`.
5. `control_p3_full_grid_not_corner_free`: Proves `¬ CornerFree2D 7 (fun _ _ => true)`.
6. `control_p4_sq_not_injective_D6_Q8`: Proves squaring injectivity genuinely requires odd order (fails on `D₆` and `Q₈`).
7. `control_p4_strict_three_way_separation_D8`: Proves strict separation `2 < 4 < 6` on `D₈`.
