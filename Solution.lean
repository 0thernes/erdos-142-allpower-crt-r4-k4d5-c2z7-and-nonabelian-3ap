-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Wave9Sovereign

/-!
# Palomar Solution Discharger (`Solution.lean`)

Zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-custom-axiom proofs matching every
declaration signature in `Challenge.lean` identically.
-/

namespace Wave9Sovereign.Solution

open Wave9Sovereign
open Wave9Sovereign.AllPowerSarkozyCRT
open Wave9Sovereign.DFlowK4D5
open Wave9Sovereign.CornersExactZ7AndCRT
open Wave9Sovereign.NonAbelianThreeWayChasm

theorem C1_fourth_power_crt_allN_109_120 :
    ∃ Q : Nat, 0 < Q ∧ ∀ N : Nat, 1 ≤ N →
      ∃ T : List Nat, T.Nodup ∧ (∀ z ∈ T, z < N) ∧ PowDiffFree 4 T ∧
        N ^ 109 ≤ (Q * T.length) ^ 120 :=
  fourth_power_crt_allN_109_120

theorem C2_fourth_power_beats_prime_ruzsa_p17 :
    (17 ^ 3 * 6) ^ 120 < (17 ^ 4) ^ 109 :=
  fourth_power_109_120_beats_best_prime_ruzsa_p17

theorem C3_sixth_power_crt_allN_18_19 :
    ∃ Q : Nat, 0 < Q ∧ ∀ N : Nat, 1 ≤ N →
      ∃ T : List Nat, T.Nodup ∧ (∀ z ∈ T, z < N) ∧ PowDiffFree 6 T ∧
        N ^ 18 ≤ (Q * T.length) ^ 19 :=
  sixth_power_crt_allN_18_19

theorem C4_cubic_composite_91_allN_137_159 :
    ∀ N : Nat, 1 ≤ N →
      ∃ T : List Nat, T.Nodup ∧ (∀ z ∈ T, z < N) ∧ PowDiffFree 3 T ∧
        N ^ 137 ≤ (115934 * T.length) ^ 159 :=
  cubic_composite_91_allN_137_159

theorem C5_fermat_prime_oriented_chain :
    ∀ (r : Nat), 2 ≤ r → IsPrime (r + 1) →
      ∃ A : RankedPowAlphabet r ((r + 1) ^ r),
        A.S.length = (r + 1) ^ (r - 1) * r ∧ A.h = r :=
  fermat_prime_oriented_chain

theorem C6_r4_allN_le_4_div_7_plus_16 :
    ∀ (N : Nat) (A : Nat → Bool), IsKAPFree A 4 N →
      7 * cardPrefix A N ≤ 4 * N + 16 :=
  r4_allN_le_4_div_7_plus_16

theorem C7_dflow_exact_plateaus :
    (IsPeriodicDFlowFree wordK4P7 4 6 7 ∧ cardPrefix wordK4P7 7 = 4) ∧
    (IsPeriodicDFlowFree wordK3P9 3 8 9 ∧ cardPrefix wordK3P9 9 = 4 ∧
      ∀ N A, IsKAPFree A 3 N → 9 * cardPrefix A N ≤ 4 * N + 16) ∧
    (IsPeriodicDFlowFree wordK5P5 5 4 5 ∧ cardPrefix wordK5P5 5 = 4 ∧
      ∀ N A, IsKAPFree A 5 N → 5 * cardPrefix A N ≤ 4 * N + 4) :=
  ⟨⟨beta4_D5_D6_exact_4_div_7.1, beta4_D5_D6_exact_4_div_7.2.1⟩,
   beta3_plateau_4_to_8_exact,
   beta5_plateau_1_to_4_exact⟩

theorem C8_exact_corners2d_z7 :
    (∃ A : Fin 7 → Fin 7 → Bool, CornerFree2D 7 A ∧ card2D 7 A = 22) ∧
    (∀ A : Fin 7 → Fin 7 → Bool, CornerFree2D 7 A → card2D 7 A ≤ 22) :=
  exact_corners2d_z7

theorem C9_corners_crt_supermultiplicative :
    (∀ {d m n M N : Nat}, 1 < m → 1 < n → Nat.gcd m n = 1 →
      HasCornerFreeD d m M → HasCornerFreeD d n N → HasCornerFreeD d (m * n) (M * N)) ∧
    HasCornerFreeD 2 21 88 ∧ HasCornerFreeD 2 35 220 :=
  ⟨fun hm hn hcop h1 h2 => corners_crt_supermultiplicative hm hn hcop h1 h2,
   corners2d_crt_corollaries.2.1,
   corners2d_crt_corollaries.2.2⟩

theorem C10_odd_order_ss_iff_eqne :
    ∀ {n : Nat} (G : FinGroup n), n % 2 = 1 → ∀ A : Fin n → Bool,
      SS3APFree G A ↔ EqNe3APFree G A :=
  fun G hodd A => odd_order_ss_iff_eqne G hodd A

theorem C11_dihedral_three_way_chasm_all_m :
    (∀ (m : Nat) (hm : 3 ≤ m) (A : Fin (2 * m) → Bool),
      SS3APFree (dihedralGroup m hm) A →
      AP3FreeMod m (rotSlice A) ∧ cardG m (refSlice A) ≤ 1 ∧ cardG (2 * m) A ≤ 1 + cardG m (rotSlice A)) ∧
    (∀ (m : Nat) (hm : 3 ≤ m) (A : Fin (2 * m) → Bool),
      Prog3APFree (dihedralGroup m hm) A ↔ (AP3FreeMod m (rotSlice A) ∧ AP3FreeMod m (refSlice A))) ∧
    (∀ (m : Nat) (hm : 3 ≤ m),
      ∃ S : Fin (2 * m) → Bool, EqNe3APFree (dihedralGroup m hm) S ∧ cardG (2 * m) S = m + 1) ∧
    (∀ (k : Nat) (hk : 2 ≤ k),
      ∃ S : Fin (2 * (2 * k)) → Bool, EqNe3APFree (dihedralGroup (2 * k) (by omega)) S ∧ cardG (2 * (2 * k)) S = 2 * k + 2) :=
  ⟨dihedral_ss_le_one_plus_r3_zm,
   dihedral_prog_iff_two_slices,
   fun m hm => ⟨_, dihedral_eqne_ge_m_plus_one m hm⟩,
   fun k hk => ⟨_, dihedral_even_eqne_ge_m_plus_two k hk⟩⟩

theorem C12_nonabelian_classification :
    (∀ A, SS3APFree (dihedralGroup 3 (by decide)) A → cardG 6 A ≤ 2) ∧
    (∀ A, Prog3APFree (dihedralGroup 3 (by decide)) A → cardG 6 A ≤ 4) ∧
    (∀ A, EqNe3APFree (dihedralGroup 3 (by decide)) A → cardG 6 A ≤ 4) ∧
    (∀ A, SS3APFree (dihedralGroup 4 (by decide)) A → cardG 8 A ≤ 2) ∧
    (∀ A, Prog3APFree (dihedralGroup 4 (by decide)) A → cardG 8 A ≤ 4) ∧
    (∀ A, EqNe3APFree (dihedralGroup 4 (by decide)) A → cardG 8 A ≤ 6) ∧
    (∀ A, SS3APFree groupQ8 A → cardG 8 A ≤ 2) ∧
    (∀ A, Prog3APFree groupQ8 A → cardG 8 A ≤ 4) ∧
    (∀ A, EqNe3APFree groupQ8 A → cardG 8 A ≤ 6) ∧
    (∀ A, Prog3APFree (dihedralGroup 9 (by decide)) A → cardG 18 A ≤ 8) ∧
    checkWitnessTriple groupF21 [0, 7, 8, 9, 15, 16, 19] [0, 1, 3, 7, 8, 10, 20] [0, 7, 8, 9, 15, 16, 19] 7 7 7 := by
  have h68 := exact_order_6_and_8_three_way
  have hpr := dihedral_prog_exact_D6_to_D18
  have hw := nonabelian_13_groups_witnesses
  exact ⟨h68.1, h68.2.1, h68.2.2.1, h68.2.2.2.1, h68.2.2.2.2.1, h68.2.2.2.2.2.1,
         h68.2.2.2.2.2.2.1, h68.2.2.2.2.2.2.2.1, h68.2.2.2.2.2.2.2.2,
         hpr.2.2.2.2.2.2, hw.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Wave9Sovereign.Solution
