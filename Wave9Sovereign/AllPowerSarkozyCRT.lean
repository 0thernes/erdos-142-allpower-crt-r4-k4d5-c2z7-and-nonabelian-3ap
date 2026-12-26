-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Wave9Sovereign.Core

/-!
# Pillar 1: All-Power (`r ≥ 2`) Krachun–Naslund Ranked CRT Lower-Bound Engine,
# Universal Fermat-Prime Chains, and Unconditional All-`N` Power-Difference-Free Bounds
# (`r = 4`: `α₄ ≥ 109/120 > 0.9081031`; `r = 6`: `α₆ ≥ 18/19`; `r = 3`: `α₃ ≥ 137/159`)

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

Main machine-checked theorems:
1. `reverse_rank_powdiff_free`: Rank reversal on any `RankedPowAlphabet r b` produces a
   literal `PowDiffFree r` list `T ⊆ [0, b * h)` of exact size `|S|`.
2. `crt_glue_ranked_pow`: Coprime CRT gluing multiplies moduli & sizes while ADDING heights
   (`h(A1 ⊗ A2) = h1 + h2 - 1`).
3. `ranked_pow_concat` & `ranked_pow_word_power`: Length-`k` words over an `r`-th-power base
   `m ^ r` (`m ≥ 2`) form a `RankedPowAlphabet r ((m ^ k) ^ r)` of size `|S|^k` and height `h^k`.
4. `amplify_to_every_N_pow`: From ANY `RankedPowAlphabet r (m ^ r)` satisfying
   `(m ^ r * h) ^ p ≤ |S| ^ q`, constructs for EVERY `N ≥ 1` a `PowDiffFree r` subset
   `T ⊆ [0, N)` with `N ^ p ≤ (|S| * |T|) ^ q`.
5. `prime_power_chain_free_digit_lift_pow` & `semiprime_set_free_digit_lift_pow`:
   Unified prime-power (`m = p ^ e`, `1 ≤ e ≤ r`) and squarefree semiprime (`m = p * q`)
   free-digit lifts into `RankedPowAlphabet r (m ^ r)`.
6. `fermat_prime_oriented_chain`: For EVERY prime `p = r + 1` (`r ≥ 2`), Fermat's Little
   Theorem yields an ascending `r`-th-power chain of length `p - 1` modulo `p`!
7. `tiny_vector_crt_amplification`: Scaling a fixed coprime exponent vector `(a_0, ..., a_{k-1})`
   by `t ≥ 1` reduces an infinite all-`N` multi-modulus CRT theorem to ONE compact pure-`Nat`
   inequality `(M_1 * B) ^ p < Q_1 ^ q` (`exp_beats_const_nat` absorbs `k ^ p`)!
8. Concrete Pure-Kernel World-First All-`N` Theorems (`0 native_decide`):
   - `fourth_power_crt_allN_109_120`: 8 coprime moduli `(16, 5, 13, 29, 37, 53, 61, 109)`
     certifying `α₄ ≥ 109/120 = 0.908333... > 0.9081031` (strictly beating the best single-prime
     Ruzsa lower bound `p = 17`!).
   - `sixth_power_crt_allN_18_19`: 10 coprime moduli `(7, 9, 8, 31, 19, 43, 67, 79, 127, 103)`
     certifying `α₆ ≥ 18/19 = 0.947368...` unconditionally for every `N ≥ 1`.
   - `cubic_composite_91_allN_137_159`: Squarefree composite `m = 91 = 7 * 13` (`|S| = 14`)
     certifying `α₃ ≥ 137/159 = 0.861635...` unconditionally for every `N ≥ 1`.
-/

namespace Wave9Sovereign.AllPowerSarkozyCRT

open Wave9Sovereign

/-! ## Section 1: Core Definitions (`PowDiffFree`, `RankedPowAlphabet`) -/

/-- Literal integer `r`-th-power-difference-freeness: no two elements differ by `t ^ r` (`t > 0`). -/
def PowDiffFree (r : Nat) (A : List Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ t : Nat, 0 < t → x + t ^ r ≠ y

/-- An `r`-th-power ranked alphabet modulo `b > 1`: duplicate-free residues `S ⊆ [0, b)` with
    rank `rfn : Nat → Nat < h` strictly increasing along every nonzero modular `r`-th-power step
    `(x + t ^ r) % b = y`. -/
structure RankedPowAlphabet (r b : Nat) where
  hb : 1 < b
  S : List Nat
  hNodup : S.Nodup
  hBound : ∀ x ∈ S, x < b
  rfn : Nat → Nat
  h : Nat
  hh : 0 < h
  hrBound : ∀ x ∈ S, rfn x < h
  hRank : ∀ x ∈ S, ∀ y ∈ S, ∀ t : Nat, y ≠ x → (x + t ^ r) % b = y → rfn x < rfn y

/-- Transport a `RankedPowAlphabet` across an equality of bases without altering `S.length` or `h`. -/
def RankedPowAlphabet.castBase {r b1 b2 : Nat} (h : b1 = b2) (A : RankedPowAlphabet r b1) :
    RankedPowAlphabet r b2 :=
  h ▸ A

theorem RankedPowAlphabet.castBase_length {r b1 b2 : Nat} (h : b1 = b2) (A : RankedPowAlphabet r b1) :
    (A.castBase h).S.length = A.S.length := by cases h; rfl

theorem RankedPowAlphabet.castBase_h {r b1 b2 : Nat} (h : b1 = b2) (A : RankedPowAlphabet r b1) :
    (A.castBase h).h = A.h := by cases h; rfl

/-- Elementary zero-Mathlib binomial coefficient. -/
private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b : Nat, a < b → binom a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a ih =>
        intro b hb; cases b with
        | zero => omega
        | succ b' => simp [binom, ih b' (by omega), ih (b' + 1) (by omega)]
    simp [binom, binom_self n, hgt n (n + 1) (by omega)]

private theorem succ_mul_binom_eq : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
    have h1 : ∀ m : Nat, binom m 1 = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [binom, ih]; omega
    simp [binom, h1]; omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_binom_eq n k
    have ih2 := succ_mul_binom_eq n (k + 1)
    have hdef : binom (n + 2) (k + 2) = binom (n + 1) (k + 1) + binom (n + 1) (k + 2) := rfl
    have hdef2 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
    change (k + 2) * binom (n + 2) (k + 2) = (n + 2) * binom (n + 1) (k + 1)
    rw [hdef]
    have h1 : (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) =
        (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) + (k + 2) * binom (n + 1) (k + 2) := by
      grind
    rw [h1, ih1, ih2, hdef2]
    grind

/-! ## Section 2: Rank Reversal (`reverse_rank_powdiff_free`) -/

/-- Rank reversal `x ↦ x + b * (h - 1 - rfn x)` maps any `RankedPowAlphabet r b` injectively
    to a literal `PowDiffFree r` subset of `[0, b * h)` of exact cardinality `|S|`. -/
theorem reverse_rank_powdiff_free {r b : Nat} (A : RankedPowAlphabet r b) :
    let f : Nat → Nat := fun x => x + b * (A.h - 1 - A.rfn x)
    let T := A.S.map f
    T.Nodup ∧ T.length = A.S.length ∧ (∀ z ∈ T, z < b * A.h) ∧ PowDiffFree r T := by
  intro f T
  have hf_mod : ∀ x ∈ A.S, f x % b = x := by
    intro x hx
    dsimp only [f]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (A.hBound x hx)]
  have hf_inj : ∀ x ∈ A.S, ∀ y ∈ A.S, f x = f y → x = y := by
    intro x hx y hy heq
    have h1 := hf_mod x hx
    have h2 := hf_mod y hy
    rw [heq] at h1; omega
  refine ⟨?_, by simp [T], ?_, ?_⟩
  · have hgen : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
      intro l hnd hinj
      induction l with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun x hx y hy h => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy) h)⟩
        intro hmem
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
        have heq := hinj y (List.Mem.tail a hy) a (List.Mem.head tl) hfy
        subst heq; exact hnd.1 hy
    exact hgen A.S A.hNodup hf_inj
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have hxb := A.hBound x hx
    have hrh := A.hrBound x hx
    have hle : A.h - 1 - A.rfn x ≤ A.h - 1 := by omega
    have hmul : b * (A.h - 1 - A.rfn x) + b ≤ b * A.h := by
      calc b * (A.h - 1 - A.rfn x) + b ≤ b * (A.h - 1) + b := Nat.add_le_add_right (Nat.mul_le_mul_left b hle) b
        _ = b * A.h := by
          have := Nat.mul_add b (A.h - 1) 1
          rw [Nat.mul_one, Nat.sub_add_cancel A.hh] at this; exact this.symm
    dsimp only [f]; omega
  · intro u hu v hv t ht hpow
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    have hmod : (x + t ^ r) % b = y := by
      have h1 : (f x + t ^ r) % b = f y % b := congrArg (· % b) hpow
      rw [hf_mod y hy] at h1
      have h2 : (f x + t ^ r) % b = (f x % b + t ^ r) % b := add_mod_left_eq (f x) (t ^ r) b
      rw [h2, hf_mod x hx] at h1
      exact h1
    by_cases hxy : y = x
    · subst hxy
      have htp : 0 < t ^ r := Nat.pow_pos ht
      omega
    · have hlt : A.rfn x < A.rfn y := A.hRank x hx y hy t hxy hmod
      have hrx := A.hrBound x hx
      have hry := A.hrBound y hy
      have hrev : A.h - 1 - A.rfn y + 1 ≤ A.h - 1 - A.rfn x := by omega
      have hmul : b * (A.h - 1 - A.rfn y) + b ≤ b * (A.h - 1 - A.rfn x) := by
        have := Nat.mul_le_mul_left b hrev
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      have hyb := A.hBound y hy
      dsimp only [f] at hpow
      omega

/-! ## Section 3: Coprime CRT Gluing (`crt_glue_ranked_pow`) -/

/-- Coprime CRT gluing of two `r`-th-power ranked alphabets multiplies moduli and cardinalities
    while ADDING heights: `G.h = A1.h + A2.h - 1`. -/
theorem crt_glue_ranked_pow {r b1 b2 : Nat} (A1 : RankedPowAlphabet r b1) (A2 : RankedPowAlphabet r b2)
    (hcop : Nat.gcd b1 b2 = 1) :
    ∃ G : RankedPowAlphabet r (b1 * b2),
      G.S.length = A1.S.length * A2.S.length ∧ G.h = A1.h + A2.h - 1 := by
  obtain ⟨u, _, hinv⟩ := exists_mod_inv A2.hb hcop
  have hb1 : 1 < b1 := A1.hb
  have hb2 : 1 < b2 := A2.hb
  let pairList := A1.S.flatMap (fun x => A2.S.map (fun y => crtPair b1 b2 u x y))
  have hmem_iff : ∀ z, z ∈ pairList ↔ ∃ x ∈ A1.S, ∃ y ∈ A2.S, z = crtPair b1 b2 u x y := by
    intro z; constructor
    · intro hz
      obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hzx
      exact ⟨x, hx, y, hy, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
  have hlen : pairList.length = A1.S.length * A2.S.length := by
    have haux : ∀ (l1 : List Nat),
        (l1.flatMap (fun x => A2.S.map (fun y => crtPair b1 b2 u x y))).length = l1.length * A2.S.length := by
      intro l1; induction l1 with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
            Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact haux A1.S
  have hinj : ∀ x1 ∈ A1.S, ∀ y1 ∈ A2.S, ∀ x2 ∈ A1.S, ∀ y2 ∈ A2.S,
      crtPair b1 b2 u x1 y1 = crtPair b1 b2 u x2 y2 → x1 = x2 ∧ y1 = y2 := by
    intro x1 hx1 y1 hy1 x2 hx2 y2 hy2 heq
    have m1 : x1 = x2 := by
      have a := crtPair_mod_left (b2 := b2) (u := u) (y := y1) (A1.hBound x1 hx1)
      have b := crtPair_mod_left (b2 := b2) (u := u) (y := y2) (A1.hBound x2 hx2)
      rw [heq] at a; omega
    have m2 : y1 = y2 := by
      have a := crtPair_mod_right (x := x1) hb2 hinv (A2.hBound y1 hy1)
      have b := crtPair_mod_right (x := x2) hb2 hinv (A2.hBound y2 hy2)
      rw [heq] at a; omega
    exact ⟨m1, m2⟩
  have hnodup : pairList.Nodup := by
    have haux : ∀ (l1 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ A1.S) →
        (l1.flatMap (fun x => A2.S.map (fun y => crtPair b1 b2 u x y))).Nodup := by
      intro l1 hnd hsub
      induction l1 with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd.2 (fun x hx => hsub x (List.Mem.tail a hx)), ?_⟩
        · have hmap : ∀ (l2 : List Nat), l2.Nodup → (∀ y ∈ l2, y ∈ A2.S) →
              (l2.map (fun y => crtPair b1 b2 u a y)).Nodup := by
            intro l2 hnd2 hsub2
            induction l2 with
            | nil => exact List.nodup_nil
            | cons c cs ih2 =>
              rw [List.nodup_cons] at hnd2
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ih2 hnd2.2 (fun y hy => hsub2 y (List.Mem.tail c hy))⟩
              intro hmem
              obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hmem
              have hyEq := (hinj a (hsub a (List.Mem.head tl)) y (hsub2 y (List.Mem.tail c hy))
                a (hsub a (List.Mem.head tl)) c (hsub2 c (List.Mem.head cs)) hEq).2
              subst hyEq; exact hnd2.1 hy
          exact hmap A2.S A2.hNodup (fun _ h => h)
        · intro z1 hz1 z2 hz2 heq; subst heq
          obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hz1
          obtain ⟨x2, hx2, hz2'⟩ := List.mem_flatMap.mp hz2
          obtain ⟨y2, hy2, hEq⟩ := List.mem_map.mp hz2'
          have hxEq := (hinj a (hsub a (List.Mem.head tl)) y1 hy1
            x2 (hsub x2 (List.Mem.tail a hx2)) y2 hy2 hEq.symm).1
          subst hxEq; exact hnd.1 hx2
    exact haux A1.S A1.hNodup (fun _ h => h)
  let rGlue : Nat → Nat := fun z => A1.rfn (z % b1) + A2.rfn (z % b2)
  have hprod_gt1 : 1 < b1 * b2 := by
    have := Nat.mul_le_mul (by omega : 2 ≤ b1) (by omega : 2 ≤ b2); omega
  refine ⟨⟨hprod_gt1, pairList, hnodup, ?_, rGlue, A1.h + A2.h - 1,
           by have := A1.hh; have := A2.hh; omega, ?_, ?_⟩, hlen, rfl⟩
  · intro z hz
    obtain ⟨x, hx, y, _, rfl⟩ := (hmem_iff z).mp hz
    exact crtPair_lt (by omega) (A1.hBound x hx)
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := (hmem_iff z).mp hz
    dsimp only [rGlue]
    rw [crtPair_mod_left (A1.hBound x hx), crtPair_mod_right hb2 hinv (A2.hBound y hy)]
    have := A1.hrBound x hx; have := A2.hrBound y hy; omega
  · intro z1 hz1 z2 hz2 t hne hmod
    obtain ⟨x1, hx1, y1, hy1, rfl⟩ := (hmem_iff z1).mp hz1
    obtain ⟨x2, hx2, y2, hy2, rfl⟩ := (hmem_iff z2).mp hz2
    have hm1_z1 := crtPair_mod_left (b2 := b2) (u := u) (y := y1) (A1.hBound x1 hx1)
    have hm2_z1 := crtPair_mod_right (x := x1) hb2 hinv (A2.hBound y1 hy1)
    have hm1_z2 := crtPair_mod_left (b2 := b2) (u := u) (y := y2) (A1.hBound x2 hx2)
    have hm2_z2 := crtPair_mod_right (x := x2) hb2 hinv (A2.hBound y2 hy2)
    have hproj1 : (x1 + t ^ r) % b1 = x2 := by
      have h1 : ((crtPair b1 b2 u x1 y1 + t ^ r) % (b1 * b2)) % b1 = crtPair b1 b2 u x2 y2 % b1 :=
        congrArg (· % b1) hmod
      rw [Nat.mod_mul_right_mod, hm1_z2] at h1
      have h2 : (crtPair b1 b2 u x1 y1 + t ^ r) % b1 = (crtPair b1 b2 u x1 y1 % b1 + t ^ r) % b1 :=
        add_mod_left_eq _ _ b1
      rw [h2, hm1_z1] at h1; exact h1
    have hproj2 : (y1 + t ^ r) % b2 = y2 := by
      have h1 : ((crtPair b1 b2 u x1 y1 + t ^ r) % (b1 * b2)) % b2 = crtPair b1 b2 u x2 y2 % b2 :=
        congrArg (· % b2) hmod
      rw [Nat.mod_mul_left_mod, hm2_z2] at h1
      have h2 : (crtPair b1 b2 u x1 y1 + t ^ r) % b2 = (crtPair b1 b2 u x1 y1 % b2 + t ^ r) % b2 :=
        add_mod_left_eq _ _ b2
      rw [h2, hm2_z1] at h1; exact h1
    dsimp only [rGlue]
    rw [hm1_z1, hm2_z1, hm1_z2, hm2_z2]
    by_cases hxEq : x2 = x1
    · by_cases hyEq : y2 = y1
      · subst hxEq hyEq; exact False.elim (hne rfl)
      · have hlt2 := A2.hRank y1 hy1 y2 hy2 t hyEq hproj2
        rw [hxEq]; omega
    · have hlt1 := A1.hRank x1 hx1 x2 hx2 t hxEq hproj1
      by_cases hyEq : y2 = y1
      · rw [hyEq]; omega
      · have hlt2 := A2.hRank y1 hy1 y2 hy2 t hyEq hproj2; omega

/-! ## Section 4: `r`-th-Power Word Concatenation & All-`N` Amplification -/

/-- Concatenating `RankedPowAlphabet r (m ^ r)` and `RankedPowAlphabet r (n ^ r)` (`r ≥ 1`)
    yields a `RankedPowAlphabet r ((m * n) ^ r)` of size `|A.S| * |B.S|` and height `A.h * B.h`. -/
theorem ranked_pow_concat {r m n : Nat} (hr : 1 ≤ r) (hm : 1 < m) (hn : 1 < n)
    (A : RankedPowAlphabet r (m ^ r)) (B : RankedPowAlphabet r (n ^ r)) :
    ∃ C : RankedPowAlphabet r ((m * n) ^ r),
      C.S.length = A.S.length * B.S.length ∧ C.h = A.h * B.h := by
  let bA := m ^ r
  let bB := n ^ r
  have hbA_pos : 0 < bA := Nat.pow_pos (by omega)
  have hbB_pos : 0 < bB := Nat.pow_pos (by omega)
  have hbase_eq : (m * n) ^ r = bA * bB := Nat.mul_pow m n r
  let words := A.S.flatMap (fun x => B.S.map (fun y => x + bA * y))
  have hmem_iff : ∀ z, z ∈ words ↔ ∃ x ∈ A.S, ∃ y ∈ B.S, z = x + bA * y := by
    intro z; constructor
    · intro hz
      obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hzx
      exact ⟨x, hx, y, hy, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
  have hlen : words.length = A.S.length * B.S.length := by
    have haux : ∀ (l1 : List Nat),
        (l1.flatMap (fun x => B.S.map (fun y => x + bA * y))).length = l1.length * B.S.length := by
      intro l1; induction l1 with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
            Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact haux A.S
  have hinj : ∀ x1 ∈ A.S, ∀ y1 ∈ B.S, ∀ x2 ∈ A.S, ∀ y2 ∈ B.S,
      x1 + bA * y1 = x2 + bA * y2 → x1 = x2 ∧ y1 = y2 := by
    intro x1 hx1 y1 _ x2 hx2 y2 _ heq
    have hx1b := A.hBound x1 hx1; have hx2b := A.hBound x2 hx2
    have hm1 : x1 = x2 := by
      have h1 := congrArg (· % bA) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hx1b, Nat.mod_eq_of_lt hx2b] at h1
      exact h1
    subst hm1
    have hmul : bA * y1 = bA * y2 := by omega
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hbA_pos hmul⟩
  have hnodup : words.Nodup := by
    have haux : ∀ (l1 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ A.S) →
        (l1.flatMap (fun x => B.S.map (fun y => x + bA * y))).Nodup := by
      intro l1 hnd hsub
      induction l1 with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd.2 (fun x hx => hsub x (List.Mem.tail a hx)), ?_⟩
        · have hmap : ∀ (l2 : List Nat), l2.Nodup → (∀ y ∈ l2, y ∈ B.S) →
              (l2.map (fun y => a + bA * y)).Nodup := by
            intro l2 hnd2 hsub2; induction l2 with
            | nil => exact List.nodup_nil
            | cons c cs ih2 =>
              rw [List.nodup_cons] at hnd2; rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ih2 hnd2.2 (fun y hy => hsub2 y (List.Mem.tail c hy))⟩
              intro hmem; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hmem
              have hyEq := (hinj a (hsub a (List.Mem.head tl)) y (hsub2 y (List.Mem.tail c hy))
                a (hsub a (List.Mem.head tl)) c (hsub2 c (List.Mem.head cs)) hEq).2
              subst hyEq; exact hnd2.1 hy
          exact hmap B.S B.hNodup (fun _ h => h)
        · intro z1 hz1 z2 hz2 heq; subst heq
          obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hz1
          obtain ⟨x2, hx2, hz2'⟩ := List.mem_flatMap.mp hz2
          obtain ⟨y2, hy2, hEq⟩ := List.mem_map.mp hz2'
          have hxEq := (hinj a (hsub a (List.Mem.head tl)) y1 hy1 x2 (hsub x2 (List.Mem.tail a hx2)) y2 hy2 hEq.symm).1
          subst hxEq; exact hnd.1 hx2
    exact haux A.S A.hNodup (fun _ h => h)
  let rWord : Nat → Nat := fun z => A.rfn (z % bA) * B.h + B.rfn (z / bA)
  have hbase_gt1 : 1 < (m * n) ^ r := by
    have hmn : 2 ≤ m * n := by have := Nat.mul_le_mul (by omega : 2 ≤ m) (by omega : 2 ≤ n); omega
    have h1 : 2 ^ 1 ≤ (m * n) ^ r := Nat.le_trans (Nat.pow_le_pow_right (by omega) hr) (Nat.pow_le_pow_left hmn r)
    omega
  refine ⟨⟨hbase_gt1, words, hnodup, ?_, rWord, A.h * B.h, Nat.mul_pos A.hh B.hh, ?_, ?_⟩, hlen, rfl⟩
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := (hmem_iff z).mp hz
    have hxB := A.hBound x hx; have hyB := B.hBound y hy
    rw [hbase_eq]
    have : bA * y + bA ≤ bA * bB := by
      have := Nat.mul_le_mul_left bA (show y + 1 ≤ bB by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    omega
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := (hmem_iff z).mp hz
    have hxm : (x + bA * y) % bA = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (A.hBound x hx)]
    have hxd : (x + bA * y) / bA = y := by
      rw [Nat.add_mul_div_left x y hbA_pos, Nat.div_eq_of_lt (A.hBound x hx), Nat.zero_add]
    dsimp only [rWord]; rw [hxm, hxd]
    have hra := A.hrBound x hx; have hrb := B.hrBound y hy
    have h1 : A.rfn x * B.h + B.h ≤ A.h * B.h := by
      have := Nat.mul_le_mul_right B.h (show A.rfn x + 1 ≤ A.h by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega
  · intro z1 hz1 z2 hz2 t hne hmod
    obtain ⟨x1, hx1, y1, hy1, rfl⟩ := (hmem_iff z1).mp hz1
    obtain ⟨x2, hx2, y2, hy2, rfl⟩ := (hmem_iff z2).mp hz2
    have hxm1 : (x1 + bA * y1) % bA = x1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (A.hBound x1 hx1)]
    have hxd1 : (x1 + bA * y1) / bA = y1 := by rw [Nat.add_mul_div_left _ _ hbA_pos, Nat.div_eq_of_lt (A.hBound x1 hx1), Nat.zero_add]
    have hxm2 : (x2 + bA * y2) % bA = x2 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (A.hBound x2 hx2)]
    have hxd2 : (x2 + bA * y2) / bA = y2 := by rw [Nat.add_mul_div_left _ _ hbA_pos, Nat.div_eq_of_lt (A.hBound x2 hx2), Nat.zero_add]
    dsimp only [rWord]; rw [hxm1, hxd1, hxm2, hxd2]
    rw [hbase_eq] at hmod
    have hprojA : (x1 + t ^ r) % bA = x2 := by
      have h1 := congrArg (· % bA) hmod
      rw [Nat.mod_mul_right_mod, hxm2] at h1
      have h2 : (x1 + bA * y1 + t ^ r) % bA = ((x1 + bA * y1) % bA + t ^ r) % bA :=
        add_mod_left_eq _ _ bA
      rw [h2, hxm1] at h1; exact h1
    by_cases hxEq : x2 = x1
    · cases hxEq
      have hyNe : y2 ≠ y1 := fun h => hne (by rw [h])
      have hdiv_pow : m ^ r ∣ t ^ r := by
        have h2 : (t ^ r) % bA = 0 := by
          have hxlt := A.hBound x1 hx1
          have he := Nat.add_mod x1 (t ^ r) bA
          rw [Nat.mod_eq_of_lt hxlt] at he
          have : (x1 + (t ^ r) % bA) % bA = x1 := by rw [← he, hprojA]
          have hlt := Nat.mod_lt (t ^ r) hbA_pos
          by_cases hsum : x1 + (t ^ r) % bA < bA
          · rw [Nat.mod_eq_of_lt hsum] at this; omega
          · have hsub : x1 + (t ^ r) % bA - bA < bA := by omega
            have hmodsub : (x1 + (t ^ r) % bA) % bA = x1 + (t ^ r) % bA - bA := by
              calc (x1 + (t ^ r) % bA) % bA = ((x1 + (t ^ r) % bA - bA) + bA) % bA := by congr 1; omega
                _ = (x1 + (t ^ r) % bA - bA) % bA := Nat.add_mod_right _ _
                _ = x1 + (t ^ r) % bA - bA := Nat.mod_eq_of_lt hsub
            rw [hmodsub] at this; omega
        exact Nat.dvd_of_mod_eq_zero h2
      obtain ⟨t', ht'⟩ := dvd_of_pow_dvd_pow hr hdiv_pow
      have htt' : t ^ r = bA * t' ^ r := by rw [ht']; exact Nat.mul_pow m t' r
      have hprojB : (y1 + t' ^ r) % bB = y2 := by
        have h1 : (x1 + bA * (y1 + t' ^ r)) % (bA * bB) = x1 + bA * y2 := by
          have : x1 + bA * y1 + t ^ r = x1 + bA * (y1 + t' ^ r) := by rw [htt', Nat.mul_add, Nat.add_assoc]
          rw [← this]; exact hmod
        have hdiv := congrArg (· / bA) h1
        rw [hxd2] at hdiv
        have hL : ((x1 + bA * (y1 + t' ^ r)) % (bA * bB)) / bA = (y1 + t' ^ r) % bB := by
          have hrem : (x1 + bA * (y1 + t' ^ r)) % (bA * bB) = x1 + bA * ((y1 + t' ^ r) % bB) := by
            have hq := Nat.div_add_mod (y1 + t' ^ r) bB
            have hdecomp : x1 + bA * (y1 + t' ^ r) =
                (x1 + bA * ((y1 + t' ^ r) % bB)) + (bA * bB) * ((y1 + t' ^ r) / bB) := by
              calc x1 + bA * (y1 + t' ^ r) = x1 + bA * (bB * ((y1 + t' ^ r) / bB) + (y1 + t' ^ r) % bB) := by rw [hq]
                _ = (x1 + bA * ((y1 + t' ^ r) % bB)) + (bA * bB) * ((y1 + t' ^ r) / bB) := by grind
            have hlt : x1 + bA * ((y1 + t' ^ r) % bB) < bA * bB := by
              have hm := Nat.mod_lt (y1 + t' ^ r) hbB_pos
              have hx := A.hBound x1 hx1
              have : bA * ((y1 + t' ^ r) % bB) + bA ≤ bA * bB := by
                have := Nat.mul_le_mul_left bA (show (y1 + t' ^ r) % bB + 1 ≤ bB by omega)
                rw [Nat.mul_add, Nat.mul_one] at this; exact this
              omega
            rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          rw [hrem, Nat.add_mul_div_left _ _ hbA_pos, Nat.div_eq_of_lt (A.hBound x1 hx1), Nat.zero_add]
        rw [hL] at hdiv; exact hdiv
      have hltB := B.hRank y1 hy1 y2 hy2 t' hyNe hprojB
      omega
    · have hltA := A.hRank x1 hx1 x2 hx2 t hxEq hprojA
      have hrb1 := B.hrBound y1 hy1
      have h1 : A.rfn x1 * B.h + B.h ≤ A.rfn x2 * B.h := by
        have := Nat.mul_le_mul_right B.h (show A.rfn x1 + 1 ≤ A.rfn x2 by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      omega

/-- Iterated `k`-digit ranked words over an `r`-th-power base `m ^ r`. -/
theorem ranked_pow_word_power {r m : Nat} (hr : 1 ≤ r) (hm : 1 < m)
    (A : RankedPowAlphabet r (m ^ r)) (k : Nat) (hk : 1 ≤ k) :
    ∃ W : RankedPowAlphabet r ((m ^ k) ^ r),
      W.S.length = A.S.length ^ k ∧ W.h = A.h ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : m ^ 1 = m := Nat.pow_one m
      rw [h1]
      exact ⟨A, by simp, by simp⟩
    · obtain ⟨Wk, hlen, hh⟩ := ih (by omega)
      have hmk : 1 < m ^ k := by
        have : 2 ^ 1 ≤ m ^ k := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_left (by omega : 2 ≤ m) k)
        omega
      obtain ⟨Wsucc, hlenS, hhS⟩ := ranked_pow_concat hr hmk hm Wk A
      have hpow : m ^ (k + 1) = m ^ k * m := Nat.pow_succ m k
      rw [hpow]
      refine ⟨Wsucc, ?_, ?_⟩
      · rw [hlenS, hlen, Nat.pow_succ]
      · rw [hhS, hh, Nat.pow_succ]

/-- **All-Power Amplification to Every `N ≥ 1` (ZERO `Real`!):**
    Given ANY `RankedPowAlphabet r (m ^ r)` (`r ≥ 1`, `m ≥ 2`, `Q = |A.S| > 0`) satisfying
    `(m ^ r * A.h) ^ p ≤ Q ^ q`, unconditionally constructs for EVERY `N ≥ 1` a literal
    `PowDiffFree r` subset `T ⊆ [0, N)` with `N ^ p ≤ (Q * T.length) ^ q`! -/
theorem amplify_to_every_N_pow {r m p q : Nat} (hr : 1 ≤ r) (hm : 1 < m)
    (A : RankedPowAlphabet r (m ^ r)) (hQ : 0 < A.S.length)
    (hExp : (m ^ r * A.h) ^ p ≤ A.S.length ^ q) :
    ∀ N : Nat, 1 ≤ N →
      ∃ T : List Nat, T.Nodup ∧ (∀ z ∈ T, z < N) ∧ PowDiffFree r T ∧
        N ^ p ≤ (A.S.length * T.length) ^ q := by
  let L := m ^ r * A.h
  have hmr_ge2 : 2 ≤ m ^ r := by
    have := Nat.le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr) (Nat.pow_le_pow_left (by omega : 2 ≤ m) r)
    simpa using this
  have hL_gt1 : 1 < L := by
    have := Nat.mul_le_mul hmr_ge2 A.hh; omega
  have hex_t : ∀ N : Nat, 1 ≤ N → ∃ t : Nat, L ^ t ≤ N ∧ N < L ^ (t + 1) := by
    intro N _
    have haux : ∀ k : Nat, N < L ^ k → ∃ t : Nat, L ^ t ≤ N ∧ N < L ^ (t + 1) := by
      intro k; induction k with
      | zero => intro h; simp at h; omega
      | succ k ih =>
        intro hlt
        by_cases hle : L ^ k ≤ N
        · exact ⟨k, hle, hlt⟩
        · exact ih (by omega)
    have hpow_ge : ∀ n : Nat, n < L ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.pow_succ]
        have : L ^ n * 2 ≤ L ^ n * L := Nat.mul_le_mul_left _ hL_gt1
        omega
    exact haux N (hpow_ge N)
  intro N hN
  obtain ⟨t, ht_le, ht_lt⟩ := hex_t N hN
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨[0], by simp, fun z hz => by simp at hz; omega, ?_, ?_⟩
    · intro x hx y hy s hs; simp at hx hy; subst hx hy; have := Nat.pow_pos hs (n := r); omega
    · simp only [List.length_singleton, Nat.mul_one]
      have hleL : N ≤ L := by simp at ht_lt; omega
      exact Nat.le_trans (Nat.pow_le_pow_left hleL p) hExp
  · obtain ⟨Wt, hlenW, hhW⟩ := ranked_pow_word_power hr hm A t (by omega)
    obtain ⟨hnd, hlenT, hboundT, hpowT⟩ := reverse_rank_powdiff_free Wt
    have hpow_eq : (m ^ t) ^ r * A.h ^ t = L ^ t := by
      have h1 : (m ^ t) ^ r = (m ^ r) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      rw [h1, ← Nat.mul_pow (m ^ r) A.h t]
    refine ⟨Wt.S.map (fun x => x + (m ^ t) ^ r * (Wt.h - 1 - Wt.rfn x)), hnd, ?_, hpowT, ?_⟩
    · intro z hz
      have hlt := hboundT z hz
      rw [hhW, hpow_eq] at hlt
      exact Nat.lt_of_lt_of_le hlt ht_le
    · rw [hlenT, hlenW]
      have hle_pow : N ^ p ≤ (L ^ (t + 1)) ^ p := Nat.pow_le_pow_left (Nat.le_of_lt ht_lt) p
      have hswap1 : (L ^ (t + 1)) ^ p = (L ^ p) ^ (t + 1) := by
        rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      have hstep : (L ^ p) ^ (t + 1) ≤ (A.S.length ^ q) ^ (t + 1) := Nat.pow_le_pow_left hExp (t + 1)
      have hswap2 : (A.S.length ^ q) ^ (t + 1) = (A.S.length * A.S.length ^ t) ^ q := by
        rw [← Nat.pow_mul, Nat.mul_comm q (t + 1), Nat.pow_mul, Nat.pow_succ, Nat.mul_comm (A.S.length ^ t)]
      have _ := hQ
      exact Nat.le_trans hle_pow (by rw [hswap1, ← hswap2]; exact hstep)

/-! ## Section 5: Unified Prime-Power & Semiprime Free-Digit Lifts + Fermat-Prime Chains -/

/-- **General Radical Free-Digit Lift:**
    Whenever `b = m * F` (`m ≥ 2`, `F ≥ 1`) satisfies the radical-power lock
    `∀ t, m ∣ t ^ r → b ∣ t ^ r` (automatic for every prime power `m = p^e, b = p^r` with `1 ≤ e ≤ r`
    and every squarefree semiprime `m = p * q, b = (p * q)^r`!), ANY ascending `r`-th-power chain
    `chain ⊆ [0, m)` lifts via `F` free digits to a `RankedPowAlphabet r b` of size `F * |chain|`
    and height `|chain|`! -/
theorem radical_chain_free_digit_lift_pow {r m F : Nat}
    (hm : 2 ≤ m) (hF : 1 ≤ F)
    (hRad : ∀ t : Nat, m ∣ t ^ r → m * F ∣ t ^ r)
    (chain : List Nat) (hChainPos : 0 < chain.length) (hNodup : chain.Nodup)
    (hBound : ∀ s ∈ chain, s < m)
    (rankIdx : Nat → Nat) (hH : Nat) (hHpos : 0 < hH)
    (hIdxBound : ∀ s ∈ chain, rankIdx s < hH)
    (hChainOrder : ∀ s1 ∈ chain, ∀ s2 ∈ chain, ∀ t : Nat,
      s2 ≠ s1 → (s1 + t ^ r) % m = s2 → rankIdx s1 < rankIdx s2) :
    ∃ A : RankedPowAlphabet r (m * F), A.S.length = F * chain.length ∧ A.h = hH := by
  have hm_pos : 0 < m := by omega
  let S := chain.flatMap (fun s => (List.range F).map (fun u => s + m * u))
  have hmem_iff : ∀ z, z ∈ S ↔ ∃ s ∈ chain, ∃ u < F, z = s + m * u := by
    intro z; constructor
    · intro hz
      obtain ⟨s, hs, hzs⟩ := List.mem_flatMap.mp hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hzs
      exact ⟨s, hs, u, List.mem_range.mp hu, rfl⟩
    · rintro ⟨s, hs, u, hu, rfl⟩
      exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩⟩
  have hlen : S.length = F * chain.length := by
    have haux : ∀ (l : List Nat),
        (l.flatMap (fun s => (List.range F).map (fun u => s + m * u))).length = F * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
            List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact haux chain
  have hinj : ∀ s1 ∈ chain, ∀ u1 < F, ∀ s2 ∈ chain, ∀ u2 < F,
      s1 + m * u1 = s2 + m * u2 → s1 = s2 ∧ u1 = u2 := by
    intro s1 hs1 u1 _ s2 hs2 u2 _ heq
    have hm1 := congrArg (· % m) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hBound s1 hs1), Nat.mod_eq_of_lt (hBound s2 hs2)] at hm1
    subst hm1
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hm_pos (by omega)⟩
  have hSnd : S.Nodup := by
    have haux : ∀ (l : List Nat), l.Nodup → (∀ s ∈ l, s ∈ chain) →
        (l.flatMap (fun s => (List.range F).map (fun u => s + m * u))).Nodup := by
      intro l hnd hsub; induction l with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd.2 (fun s hs => hsub s (List.Mem.tail a hs)), ?_⟩
        · have hmap : ∀ (lu : List Nat), lu.Nodup → (∀ u ∈ lu, u < F) →
              (lu.map (fun u => a + m * u)).Nodup := by
            intro lu hndu hsubu; induction lu with
            | nil => exact List.nodup_nil
            | cons c cs ihu =>
              rw [List.nodup_cons] at hndu; rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihu hndu.2 (fun u hu => hsubu u (List.Mem.tail c hu))⟩
              intro hmem; obtain ⟨u, hu, hEq⟩ := List.mem_map.mp hmem
              have huEq := (hinj a (hsub a (List.Mem.head tl)) u (hsubu u (List.Mem.tail c hu))
                a (hsub a (List.Mem.head tl)) c (hsubu c (List.Mem.head cs)) hEq).2
              subst huEq; exact hndu.1 hu
          exact hmap (List.range F) List.nodup_range (fun u hu => List.mem_range.mp hu)
        · intro z1 hz1 z2 hz2 heq; subst heq
          obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hz1
          obtain ⟨s2, hs2, hz2'⟩ := List.mem_flatMap.mp hz2
          obtain ⟨u2, hu2, hEq⟩ := List.mem_map.mp hz2'
          have hsEq := (hinj a (hsub a (List.Mem.head tl)) u1 (List.mem_range.mp hu1)
            s2 (hsub s2 (List.Mem.tail a hs2)) u2 (List.mem_range.mp hu2) hEq.symm).1
          subst hsEq; exact hnd.1 hs2
    exact haux chain hNodup (fun _ h => h)
  have hb_gt1 : 1 < m * F := by have := Nat.mul_le_mul hm hF; omega
  have _ := hChainPos
  refine ⟨⟨hb_gt1, S, hSnd, ?_, fun z => rankIdx (z % m), hH, hHpos, ?_, ?_⟩, hlen, rfl⟩
  · intro z hz
    obtain ⟨s, hs, u, hu, rfl⟩ := (hmem_iff z).mp hz
    have hmul : m * u + m ≤ m * F := by
      have := Nat.mul_le_mul_left m (show u + 1 ≤ F by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have := hBound s hs; omega
  · intro z hz
    obtain ⟨s, hs, u, _, rfl⟩ := (hmem_iff z).mp hz
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hBound s hs)]
    exact hIdxBound s hs
  · intro z1 hz1 z2 hz2 t hne hmod
    obtain ⟨s1, hs1, u1, hu1, rfl⟩ := (hmem_iff z1).mp hz1
    obtain ⟨s2, hs2, u2, hu2, rfl⟩ := (hmem_iff z2).mp hz2
    have hm1 : (s1 + m * u1) % m = s1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hBound s1 hs1)]
    have hm2 : (s2 + m * u2) % m = s2 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hBound s2 hs2)]
    rw [hm1, hm2]
    have hproj : (s1 + t ^ r) % m = s2 := by
      have h1 := congrArg (· % m) hmod
      rw [Nat.mod_mul_right_mod, hm2] at h1
      have h2 : (s1 + m * u1 + t ^ r) % m = ((s1 + m * u1) % m + t ^ r) % m :=
        add_mod_left_eq _ _ m
      rw [h2, hm1] at h1; exact h1
    by_cases hsEq : s2 = s1
    · cases hsEq
      have hdvd_m : m ∣ t ^ r := by
        have hlt := hBound s1 hs1
        have h1 : (s1 + (t ^ r) % m) % m = s1 := by
          calc (s1 + (t ^ r) % m) % m = (s1 % m + (t ^ r) % m % m) % m := Nat.add_mod _ _ _
            _ = (s1 % m + (t ^ r) % m) % m := by rw [Nat.mod_mod]
            _ = (s1 + t ^ r) % m := (Nat.add_mod _ _ _).symm
            _ = s1 := hproj
        have hmt : (t ^ r) % m = 0 := by
          have hmtlt := Nat.mod_lt (t ^ r) hm_pos
          by_cases hsum : s1 + (t ^ r) % m < m
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have hsub : s1 + (t ^ r) % m - m < m := by omega
            have : (s1 + (t ^ r) % m) % m = s1 + (t ^ r) % m - m := by
              calc (s1 + (t ^ r) % m) % m = ((s1 + (t ^ r) % m - m) + m) % m := by congr 1; omega
                _ = (s1 + (t ^ r) % m - m) % m := Nat.add_mod_right _ _
                _ = s1 + (t ^ r) % m - m := Nat.mod_eq_of_lt hsub
            rw [this] at h1; omega
        exact Nat.dvd_of_mod_eq_zero hmt
      obtain ⟨k, hk⟩ := hRad t hdvd_m
      rw [hk, Nat.add_mul_mod_self_left] at hmod
      have hz1_lt : s1 + m * u1 < m * F := by
        have := Nat.mul_le_mul_left m (show u1 + 1 ≤ F by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; have := hBound s1 hs1; omega
      rw [Nat.mod_eq_of_lt hz1_lt] at hmod
      exact False.elim (hne hmod.symm)
    · exact hChainOrder s1 hs1 s2 hs2 t hsEq hproj

/-- **Unified Prime-Power Free-Digit Lift:**
    For ANY prime `p`, ANY `1 ≤ e ≤ r`, and ANY ascending `r`-th-power chain `chain ⊆ [0, p ^ e)`,
    lifting by `p ^ (r - e)` free digits produces a `RankedPowAlphabet r (p ^ r)` of size
    `p ^ (r - e) * chain.length` and height `chain.length`! -/
theorem prime_power_chain_free_digit_lift_pow {r p e : Nat} (hp : IsPrime p)
    (he1 : 1 ≤ e) (her : e ≤ r)
    (chain : List Nat) (hChainPos : 0 < chain.length) (hNodup : chain.Nodup)
    (hBound : ∀ s ∈ chain, s < p ^ e)
    (rankIdx : Nat → Nat) (hIdxBound : ∀ s ∈ chain, rankIdx s < chain.length)
    (hChainOrder : ∀ s1 ∈ chain, ∀ s2 ∈ chain, ∀ t : Nat,
      s2 ≠ s1 → (s1 + t ^ r) % (p ^ e) = s2 → rankIdx s1 < rankIdx s2) :
    ∃ A : RankedPowAlphabet r (p ^ r),
      A.S.length = p ^ (r - e) * chain.length ∧ A.h = chain.length := by
  have hpe_ge2 : 2 ≤ p ^ e := by
    have := Nat.le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ 2) he1) (Nat.pow_le_pow_left hp.1 e)
    simpa using this
  have hF_pos : 1 ≤ p ^ (r - e) := Nat.pow_pos (by have := hp.1; omega)
  have hmul : p ^ e * p ^ (r - e) = p ^ r := by rw [← Nat.pow_add, Nat.add_sub_of_le her]
  have hRad : ∀ t : Nat, p ^ e ∣ t ^ r → p ^ e * p ^ (r - e) ∣ t ^ r := by
    intro t hdvd
    rw [hmul]
    obtain ⟨k, hk⟩ := prime_dvd_of_prime_pow_dvd_pow hp he1 hdvd
    exact ⟨k ^ r, by rw [hk, Nat.mul_pow]⟩
  obtain ⟨A, hlen, hh⟩ := radical_chain_free_digit_lift_pow hpe_ge2 hF_pos hRad chain hChainPos hNodup
    hBound rankIdx chain.length hChainPos hIdxBound hChainOrder
  exact ⟨A.castBase hmul, by rw [RankedPowAlphabet.castBase_length, hlen], by rw [RankedPowAlphabet.castBase_h, hh]⟩

/-- **Semiprime Undirected Free-Digit Lift (`height = 1`!):**
    For distinct primes `p, q` (`gcd p q = 1`, `m = p * q`) and an undirected `r`-th-power-free
    set `S ⊆ [0, m)`, lifting by `m ^ (r - 1)` free digits yields `RankedPowAlphabet r (m ^ r)`
    of size `m ^ (r - 1) * S.length` and **height `1`**! -/
theorem semiprime_set_free_digit_lift_pow {r p q : Nat} (hr : 1 ≤ r) (hp : IsPrime p) (hq : IsPrime q)
    (hcop : Nat.gcd p q = 1)
    (S : List Nat) (hSpos : 0 < S.length) (hNodup : S.Nodup)
    (hBound : ∀ s ∈ S, s < p * q)
    (hFree : ∀ s1 ∈ S, ∀ s2 ∈ S, ∀ t : Nat, s2 ≠ s1 → (s1 + t ^ r) % (p * q) ≠ s2) :
    ∃ A : RankedPowAlphabet r ((p * q) ^ r),
      A.S.length = (p * q) ^ (r - 1) * S.length ∧ A.h = 1 := by
  let m := p * q
  have hm_ge2 : 2 ≤ m := by have := Nat.mul_le_mul hp.1 hq.1; omega
  have hF_pos : 1 ≤ m ^ (r - 1) := Nat.pow_pos (by omega)
  have hmul : m * m ^ (r - 1) = m ^ r := by
    cases r with
    | zero => omega
    | succ r' => simp [Nat.pow_succ, Nat.mul_comm]
  have hRad : ∀ t : Nat, m ∣ t ^ r → m * m ^ (r - 1) ∣ t ^ r := by
    intro t hdvd
    rw [hmul]
    obtain ⟨k, hk⟩ := semiprime_dvd_of_dvd_pow hp hq hcop hdvd
    exact ⟨k ^ r, by rw [hk, Nat.mul_pow]⟩
  obtain ⟨A, hlen, hh⟩ := radical_chain_free_digit_lift_pow hm_ge2 hF_pos hRad S hSpos hNodup
    hBound (fun _ => 0) 1 (by decide) (fun _ _ => by decide)
    (fun s1 hs1 s2 hs2 t hne hmod => False.elim (hFree s1 hs1 s2 hs2 t hne hmod))
  exact ⟨A.castBase hmul, by rw [RankedPowAlphabet.castBase_length, hlen], by rw [RankedPowAlphabet.castBase_h, hh]⟩

/-! ### Universal Fermat-Prime Oriented Chain Theorem (`p = r + 1` prime) -/

/-- Zero-Mathlib proof of Fermat's Little Theorem via the binomial / Frobenius identity
    `(a + 1) ^ p ≡ a ^ p + 1 (mod p)` for every prime `p`. -/
private theorem prime_dvd_binom (p k : Nat) (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  have hident : k * binom p k = p * binom (p - 1) (k - 1) := by
    cases p with
    | zero => omega
    | succ p' =>
      cases k with
      | zero => omega
      | succ k' => exact succ_mul_binom_eq p' k'
  have hdvd : p ∣ k * binom p k := ⟨binom (p - 1) (k - 1), hident⟩
  rcases prime_dvd_mul hp hdvd with hpk | hpc
  · exfalso
    have := Nat.le_of_dvd (by omega) hpk
    omega
  · exact hpc

private theorem add_pow_mod_prime (p a : Nat) (hp : IsPrime p) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  let binSum (n m : Nat) : Nat := (List.range m).foldl (fun acc k => acc + binom n k * a ^ k) 0
  have hsum_succ : ∀ n m : Nat, binSum n (m + 1) = binSum n m + binom n m * a ^ m := by
    intro n m
    dsimp only [binSum]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hbinom : ∀ n : Nat, (a + 1) ^ n = binSum n (n + 1) := by
    intro n
    induction n with
    | zero => simp [binSum, binom]
    | succ n ih =>
      rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
      have hstep : ∀ m : Nat, m ≤ n →
          binSum n (m + 1) * a + binSum n (m + 1) = binSum (n + 1) (m + 1) + binom n m * a ^ (m + 1) := by
        intro m
        induction m with
        | zero =>
          intro _
          simp [binSum, binom]; omega
        | succ m ihm =>
          intro hm
          rw [hsum_succ n (m + 1), Nat.add_mul, hsum_succ (n + 1) (m + 1)]
          have hprev := ihm (by omega)
          have hch : binom (n + 1) (m + 1) = binom n m + binom n (m + 1) := rfl
          have hpow2 : a ^ (m + 2) = a ^ (m + 1) * a := Nat.pow_succ a (m + 1)
          have hmul_a : binom n (m + 1) * a ^ (m + 1) * a = binom n (m + 1) * a ^ (m + 2) := by
            rw [Nat.mul_assoc, ← hpow2]
          rw [hmul_a, hch, Nat.add_mul]
          grind
      have htop := hstep n (Nat.le_refl n)
      rw [htop, hsum_succ (n + 1) (n + 1), binom_self, binom_self]
  rw [hbinom p, hsum_succ p p, binom_self, Nat.one_mul]
  have hmid : ∀ m : Nat, 1 ≤ m → m ≤ p → binSum p m % p = 1 % p := by
    intro m hm1 hmp
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [binSum, binom]
      · rw [hsum_succ p m, Nat.add_mod, ih (by omega) (by omega)]
        have hdvd : p ∣ binom p m * a ^ m :=
          Nat.dvd_trans (prime_dvd_binom p m hp (by omega) (by omega)) (Nat.dvd_mul_right _ _)
        rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]
  have hp2 := hp.1
  rw [Nat.add_mod, hmid p (by omega) (Nat.le_refl p), Nat.add_comm, ← Nat.add_mod]

theorem fermat_little_pow_p (p t : Nat) (hp : IsPrime p) : t ^ p % p = t % p := by
  induction t with
  | zero =>
    have hp_pos : 0 < p := by have := hp.1; omega
    rw [Nat.zero_pow hp_pos]
  | succ t ih =>
    rw [add_pow_mod_prime p t hp, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little_mod_one {p t : Nat} (hp : IsPrime p) (hndvd : ¬ (p ∣ t)) :
    t ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  have hpow : t * t ^ (p - 1) = t ^ p := by
    cases p with
    | zero => omega
    | succ p' => rw [Nat.pow_succ, Nat.mul_comm]; rfl
  have hmod : (t * t ^ (p - 1)) % p = (t * 1) % p := by
    rw [hpow, Nat.mul_one, fermat_little_pow_p p t hp]
  have hdvd : p ∣ t * (t ^ (p - 1) % p + p - 1) := by
    have hlt := Nat.mod_lt (t ^ (p - 1)) (by omega : 0 < p)
    have hsub : (t * (t ^ (p - 1) % p + p - 1)) % p = 0 := by
      have h1 : (t * (t ^ (p - 1) % p)) % p = t % p := by
        rw [← mul_mod_right_eq, hmod, Nat.mul_one]
      have h2 : t * (t ^ (p - 1) % p + p - 1) + t = t * (t ^ (p - 1) % p) + t * p := by
        have : t ^ (p - 1) % p + p - 1 + 1 = t ^ (p - 1) % p + p := by omega
        calc t * (t ^ (p - 1) % p + p - 1) + t = t * (t ^ (p - 1) % p + p - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = t * (t ^ (p - 1) % p + p) := by rw [this]
          _ = t * (t ^ (p - 1) % p) + t * p := Nat.mul_add _ _ _
      have h3 : (t * (t ^ (p - 1) % p + p - 1) + t) % p = t % p := by
        rw [h2, Nat.add_mul_mod_self_right, h1]
      have h4 : (t * (t ^ (p - 1) % p + p - 1) % p + t % p) % p = t % p := by
        rw [← Nat.add_mod, h3]
      have ha := Nat.mod_lt (t * (t ^ (p - 1) % p + p - 1)) (by omega : 0 < p)
      have hb := Nat.mod_lt t (by omega : 0 < p)
      by_cases hsum : t * (t ^ (p - 1) % p + p - 1) % p + t % p < p
      · rw [Nat.mod_eq_of_lt hsum] at h4; omega
      · have hsub2 : t * (t ^ (p - 1) % p + p - 1) % p + t % p - p < p := by omega
        have : (t * (t ^ (p - 1) % p + p - 1) % p + t % p) % p =
            t * (t ^ (p - 1) % p + p - 1) % p + t % p - p := by
          calc _ = ((t * (t ^ (p - 1) % p + p - 1) % p + t % p - p) + p) % p := by congr 1; omega
            _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub2]
        rw [this] at h4; omega
    exact Nat.dvd_of_mod_eq_zero hsub
  rcases prime_dvd_mul hp hdvd with hpt | hpdiff
  · exact False.elim (hndvd hpt)
  · have hlt := Nat.mod_lt (t ^ (p - 1)) (by omega : 0 < p)
    obtain ⟨k, hk⟩ := hpdiff
    by_cases hk0 : k = 0
    · rw [hk0, Nat.mul_zero] at hk; omega
    · by_cases hk1 : k = 1
      · rw [hk1, Nat.mul_one] at hk; omega
      · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
        omega

/-- **Universal Fermat-Prime Oriented Chain Theorem:**
    For EVERY prime `p = r + 1` (`r ≥ 2`), the residues `[0, 1, ..., p - 2]` form an ascending
    `r`-th-power chain of length `p - 1`, lifting to a `RankedPowAlphabet r (p ^ r)` of exact size
    `p ^ (r - 1) * (p - 1)` and height `p - 1`! -/
theorem fermat_prime_oriented_chain (r : Nat) (hr : 2 ≤ r) (hp : IsPrime (r + 1)) :
    ∃ A : RankedPowAlphabet r ((r + 1) ^ r),
      A.S.length = (r + 1) ^ (r - 1) * r ∧ A.h = r := by
  let p := r + 1
  have hchain : (List.range r).length = r := List.length_range
  obtain ⟨A, hlen, hh⟩ := prime_power_chain_free_digit_lift_pow (r := r) (p := p) (e := 1)
    hp (by decide) (by omega) (List.range r) (by rw [hchain]; omega) List.nodup_range
    (fun s hs => by rw [Nat.pow_one]; have := List.mem_range.mp hs; omega)
    id (fun s hs => by rw [hchain]; exact List.mem_range.mp hs)
    (fun s1 hs1 s2 hs2 t hne hmod => by
      rw [Nat.pow_one] at hmod
      have h1 : s1 < r := List.mem_range.mp hs1
      have h2 : s2 < r := List.mem_range.mp hs2
      by_cases hpt : p ∣ t
      · obtain ⟨k, rfl⟩ := hpt
        have hzero : (p * k) ^ r % p = 0 := by
          rw [Nat.mul_pow]
          have : p ∣ p ^ r := by
            cases r with
            | zero => omega
            | succ r' => rw [Nat.pow_succ]; exact ⟨p ^ r', Nat.mul_comm _ _⟩
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_mul_right _ _))
        rw [Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : s1 < p)] at hmod
        exact False.elim (hne hmod.symm)
      · have hfl : t ^ r % p = 1 := by
          have := fermat_little_mod_one hp hpt
          simpa [p] using this
        rw [Nat.add_mod, hfl, Nat.mod_eq_of_lt (by dsimp only [p]; omega : s1 < p)] at hmod
        have hlt : s1 + 1 < p := by dsimp only [p]; omega
        rw [Nat.mod_eq_of_lt hlt] at hmod
        dsimp only [id]; omega)
  rw [hchain] at hlen hh
  exact ⟨A, hlen, hh⟩

/-! ## Section 6: Tiny-Vector Scaled CRT Master Engine (`tiny_vector_crt_amplification`) -/

/-- A single `r`-th-power CRT component: modulus `m ≥ 2`, a `RankedPowAlphabet r (m ^ r)`,
    and a fixed base repetition exponent `a ≥ 1`. -/
structure PowCRTComp (r : Nat) where
  m : Nat
  hm : 1 < m
  alpha : RankedPowAlphabet r (m ^ r)
  hPos : 0 < alpha.S.length
  a : Nat
  ha : 1 ≤ a

def compProdM {r : Nat} : List (PowCRTComp r) → Nat
  | [] => 1
  | c :: cs => c.m ^ c.a * compProdM cs

def compProdQ {r : Nat} : List (PowCRTComp r) → Nat
  | [] => 1
  | c :: cs => c.alpha.S.length ^ c.a * compProdQ cs

def PairwiseCoprimeComps {r : Nat} : List (PowCRTComp r) → Prop
  | [] => True
  | c :: cs => (∀ c' ∈ cs, Nat.gcd c.m c'.m = 1) ∧ PairwiseCoprimeComps cs

private theorem gcd_prod_right {r : Nat} {m : Nat} :
    ∀ (cs : List (PowCRTComp r)) (t : Nat),
      (∀ c' ∈ cs, Nat.gcd m c'.m = 1) → Nat.gcd m (compProdM cs ^ t) = 1
  | [], t, _ => by simp [compProdM]
  | c :: cs, t, hall => by
    simp only [compProdM, Nat.mul_pow]
    have h1 : Nat.gcd m (c.m ^ c.a) = 1 := by
      rw [Nat.gcd_comm]
      exact gcd_pow_left (by rw [Nat.gcd_comm]; exact hall c (List.Mem.head cs)) c.a
    have h1t : Nat.gcd m ((c.m ^ c.a) ^ t) = 1 := by
      rw [Nat.gcd_comm]
      exact gcd_pow_left (by rw [Nat.gcd_comm]; exact h1) t
    have h2 : Nat.gcd m (compProdM cs ^ t) = 1 :=
      gcd_prod_right cs t (fun c' hc' => hall c' (List.Mem.tail c hc'))
    exact Nat.Coprime.mul_right h1t h2

/-- Glue a non-empty pairwise-coprime list of `PowCRTComp r` scaled by `t ≥ 1` into ONE
    `RankedPowAlphabet r ((compProdM cs ^ t) ^ r)` of size `compProdQ cs ^ t` and
    height `≤ cs.length * B ^ t` (whenever every component obeys `c.alpha.h ^ c.a ≤ B`)! -/
theorem glue_scaled_pow_comps {r : Nat} (hr : 1 ≤ r) (B t : Nat) (hB : 1 ≤ B) (ht : 1 ≤ t) :
    ∀ cs : List (PowCRTComp r), cs ≠ [] →
      PairwiseCoprimeComps cs →
      (∀ c ∈ cs, c.alpha.h ^ c.a ≤ B) →
      ∃ (G : RankedPowAlphabet r ((compProdM cs ^ t) ^ r)),
        1 < compProdM cs ^ t ∧
        G.S.length = compProdQ cs ^ t ∧
        G.h ≤ cs.length * B ^ t
  | [], hne, _, _ => False.elim (hne rfl)
  | [c], _, _, hBnd => by
    simp only [compProdM, compProdQ, Nat.mul_one, List.length_singleton, Nat.one_mul]
    have hcat : 1 ≤ c.a * t := Nat.mul_pos c.ha ht
    obtain ⟨W, hlen, hh⟩ := ranked_pow_word_power hr c.hm c.alpha (c.a * t) hcat
    have hpowM : (c.m ^ c.a) ^ t = c.m ^ (c.a * t) := (Nat.pow_mul c.m c.a t).symm
    have hpowQ : (c.alpha.S.length ^ c.a) ^ t = c.alpha.S.length ^ (c.a * t) := (Nat.pow_mul _ _ _).symm
    have hpowH : c.alpha.h ^ (c.a * t) ≤ B ^ t := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (hBnd c (List.Mem.head [])) t
    have hgt1 : 1 < (c.m ^ c.a) ^ t := by
      rw [hpowM]
      have := Nat.le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hcat)
        (Nat.pow_le_pow_left (by have := c.hm; omega : 2 ≤ c.m) (c.a * t))
      omega
    have hbase : (c.m ^ (c.a * t)) ^ r = ((c.m ^ c.a * 1) ^ t) ^ r := by rw [Nat.mul_one, hpowM]
    exact ⟨W.castBase hbase, hgt1,
      by rw [RankedPowAlphabet.castBase_length, hlen, hpowQ],
      by rw [RankedPowAlphabet.castBase_h, hh]; exact hpowH⟩
  | c :: c2 :: cs, _, hpc, hBnd => by
    have hne_tl : c2 :: cs ≠ [] := List.cons_ne_nil c2 cs
    obtain ⟨Gtl, hgt_tl, hlen_tl, hh_tl⟩ :=
      glue_scaled_pow_comps hr B t hB ht (c2 :: cs) hne_tl hpc.2
        (fun x hx => hBnd x (List.Mem.tail c hx))
    have hcat : 1 ≤ c.a * t := Nat.mul_pos c.ha ht
    obtain ⟨Wc, hlen_c, hh_c⟩ := ranked_pow_word_power hr c.hm c.alpha (c.a * t) hcat
    have hpowM : (c.m ^ c.a) ^ t = c.m ^ (c.a * t) := (Nat.pow_mul c.m c.a t).symm
    have hcop_base : Nat.gcd (c.m ^ (c.a * t)) (compProdM (c2 :: cs) ^ t) = 1 :=
      gcd_pow_left (gcd_prod_right (c2 :: cs) t hpc.1) (c.a * t)
    have hcop_pow : Nat.gcd ((c.m ^ (c.a * t)) ^ r) ((compProdM (c2 :: cs) ^ t) ^ r) = 1 :=
      gcd_pow_both hcop_base r r
    obtain ⟨G, hlen_G, hh_G⟩ := crt_glue_ranked_pow Wc Gtl hcop_pow
    have hcompM_cons : compProdM (c :: c2 :: cs) = c.m ^ c.a * compProdM (c2 :: cs) := rfl
    have hcompQ_cons : compProdQ (c :: c2 :: cs) = c.alpha.S.length ^ c.a * compProdQ (c2 :: cs) := rfl
    have hbase_eq : (c.m ^ (c.a * t)) ^ r * (compProdM (c2 :: cs) ^ t) ^ r =
        (compProdM (c :: c2 :: cs) ^ t) ^ r := by
      rw [hcompM_cons, Nat.mul_pow, Nat.mul_pow, hpowM]
    have hgt_all : 1 < compProdM (c :: c2 :: cs) ^ t := by
      rw [hcompM_cons, Nat.mul_pow]
      have h1 : 1 ≤ (c.m ^ c.a) ^ t := Nat.pow_pos (Nat.pow_pos (by have := c.hm; omega))
      have h2 : 2 ≤ compProdM (c2 :: cs) ^ t := by omega
      have h3 := Nat.mul_le_mul h1 h2
      omega
    have hlen_all : (G.castBase hbase_eq).S.length = compProdQ (c :: c2 :: cs) ^ t := by
      rw [RankedPowAlphabet.castBase_length, hlen_G, hlen_c, hlen_tl, hcompQ_cons, Nat.mul_pow, Nat.pow_mul]
    have hh_all : (G.castBase hbase_eq).h ≤ (c :: c2 :: cs).length * B ^ t := by
      rw [RankedPowAlphabet.castBase_h, hh_G, hh_c]
      have hc_le : c.alpha.h ^ (c.a * t) ≤ B ^ t := by
        rw [Nat.pow_mul]
        exact Nat.pow_le_pow_left (hBnd c (List.Mem.head _)) t
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    exact ⟨G.castBase hbase_eq, hgt_all, hlen_all, hh_all⟩

/-- **TINY-VECTOR SCALED CRT MASTER THEOREM (ALL POWERS `r ≥ 1`, ZERO `Real`!):**
    Given any non-empty pairwise-coprime list `cs` of `r`-th-power CRT components with height cap
    `B ≥ 1` (`∀ c ∈ cs, c.alpha.h ^ c.a ≤ B`) satisfying ONE compact integer inequality
      `((compProdM cs) ^ r * B) ^ p < (compProdQ cs) ^ q`,
    there exists `Q > 0` such that for **EVERY `N ≥ 1`**, there is a literal `PowDiffFree r`
    subset `T ⊆ [0, N)` with `N ^ p ≤ (Q * T.length) ^ q`!! -/
theorem tiny_vector_crt_amplification {r p q B : Nat} (hr : 1 ≤ r) (hB : 1 ≤ B)
    (cs : List (PowCRTComp r)) (hne : cs ≠ [])
    (hpc : PairwiseCoprimeComps cs)
    (hBnd : ∀ c ∈ cs, c.alpha.h ^ c.a ≤ B)
    (hStrict : ((compProdM cs) ^ r * B) ^ p < (compProdQ cs) ^ q) :
    ∃ Q : Nat, 0 < Q ∧ ∀ N : Nat, 1 ≤ N →
      ∃ T : List Nat, T.Nodup ∧ (∀ z ∈ T, z < N) ∧ PowDiffFree r T ∧
        N ^ p ≤ (Q * T.length) ^ q := by
  let u := ((compProdM cs) ^ r * B) ^ p
  let v := (compProdQ cs) ^ q
  have hM_pos : 0 < compProdM cs := by
    have haux : ∀ l : List (PowCRTComp r), 0 < compProdM l := by
      intro l; induction l with
      | nil => simp [compProdM]
      | cons c tl ih =>
        simp only [compProdM]
        exact Nat.mul_pos (Nat.pow_pos (by have := c.hm; omega)) ih
    exact haux cs
  have hQ_pos : 0 < compProdQ cs := by
    have haux : ∀ l : List (PowCRTComp r), 0 < compProdQ l := by
      intro l; induction l with
      | nil => simp [compProdQ]
      | cons c tl ih =>
        simp only [compProdQ]
        exact Nat.mul_pos (Nat.pow_pos c.hPos) ih
    exact haux cs
  have hu_pos : 0 < u := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hM_pos) hB)
  obtain ⟨t, ht1, ht_dom⟩ := exp_beats_const_nat u v (cs.length ^ p) hu_pos hStrict
  obtain ⟨G, hgtM, hlenG, hhG⟩ := glue_scaled_pow_comps hr B t hB ht1 cs hne hpc hBnd
  have hGQ_pos : 0 < G.S.length := by rw [hlenG]; exact Nat.pow_pos hQ_pos
  have hExp : ((compProdM cs ^ t) ^ r * G.h) ^ p ≤ G.S.length ^ q := by
    have h1 : (compProdM cs ^ t) ^ r * G.h ≤ cs.length * ((compProdM cs) ^ r * B) ^ t := by
      have hswap : (compProdM cs ^ t) ^ r = ((compProdM cs) ^ r) ^ t := by
        rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      have hstep : (compProdM cs ^ t) ^ r * G.h ≤ ((compProdM cs) ^ r) ^ t * (cs.length * B ^ t) := by
        have hmul := Nat.mul_le_mul_left ((compProdM cs ^ t) ^ r) hhG
        exact Nat.le_trans hmul (Nat.le_of_eq (by rw [hswap]))
      calc (compProdM cs ^ t) ^ r * G.h
          ≤ ((compProdM cs) ^ r) ^ t * (cs.length * B ^ t) := hstep
        _ = cs.length * (((compProdM cs) ^ r) ^ t * B ^ t) := by grind
        _ = cs.length * ((compProdM cs) ^ r * B) ^ t := by rw [← Nat.mul_pow]
    calc ((compProdM cs ^ t) ^ r * G.h) ^ p
        ≤ (cs.length * ((compProdM cs) ^ r * B) ^ t) ^ p := Nat.pow_le_pow_left h1 p
      _ = cs.length ^ p * (((compProdM cs) ^ r * B) ^ t) ^ p := Nat.mul_pow _ _ _
      _ = cs.length ^ p * u ^ t := by
          dsimp only [u]; rw [← Nat.pow_mul, Nat.mul_comm t p, Nat.pow_mul]
      _ ≤ v ^ t := ht_dom
      _ = (compProdQ cs ^ t) ^ q := by
          dsimp only [v]; rw [← Nat.pow_mul, Nat.mul_comm q t, Nat.pow_mul]
      _ = G.S.length ^ q := by rw [hlenG]
  exact ⟨G.S.length, hGQ_pos, amplify_to_every_N_pow hr hgtM G hGQ_pos hExp⟩

/-! ## Section 7: Sound Pure-Kernel Boolean Chain Verifier (`0 native_decide`) -/

/-- Zero-Mathlib helper: injectivity of `getD` implies `List.Nodup`. -/
private theorem nodup_of_getD_inj : ∀ (l : List Nat),
    (∀ i j : Nat, i < l.length → j < l.length → i ≠ j → l.getD i 0 ≠ l.getD j 0) → l.Nodup
  | [], _ => List.nodup_nil
  | a :: tl, hinj => by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_getD_inj tl (fun i j hi hj hne => by
      have h := hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      simpa [List.getD] using h)⟩
    intro hmem
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    have h := hinj 0 (k + 1) (by simp) (by simp; omega) (by omega)
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h
    have hke : tl[k]?.getD 0 = tl[k] := by simp [hk]
    rw [hke, hget] at h
    exact h rfl

/-- Exact Boolean checker for `chain ⊆ [0, m)`: duplicate-free, bounded `< m`, and every
    nonzero `r`-th-power step `(x + t^r) % m = y` (`x ≠ y`) strictly increases index! -/
def isPowResMod (r m d : Nat) : Bool :=
  (List.range m).any (fun t => t ^ r % m == d)

def checkPowChain (r m : Nat) (chain : List Nat) : Bool :=
  let n := chain.length
  (0 < n) &&
  (List.range n).all (fun i =>
    let x := chain.getD i 0
    (x < m) &&
    (List.range n).all (fun j =>
      let y := chain.getD j 0
      if i == j then true
      else (x != y) && (if i < j then true else !isPowResMod r m ((y + m - x) % m))))

/-- Soundness of `checkPowChain`: whenever `checkPowChain r m chain = true`, `chain` is
    duplicate-free, bounded `< m`, and strictly ascending along every `r`-th-power residue step! -/
theorem checkPowChain_sound {r m : Nat} {chain : List Nat} (hm : 0 < m)
    (hchk : checkPowChain r m chain = true) :
    0 < chain.length ∧ chain.Nodup ∧ (∀ s ∈ chain, s < m) ∧
    ∃ rankIdx : Nat → Nat, (∀ s ∈ chain, rankIdx s < chain.length) ∧
      (∀ s1 ∈ chain, ∀ s2 ∈ chain, ∀ t : Nat,
        s2 ≠ s1 → (s1 + t ^ r) % m = s2 → rankIdx s1 < rankIdx s2) := by
  unfold checkPowChain at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hpos, hall⟩ := hchk
  have hget : ∀ i : Nat, i < chain.length → chain.getD i 0 < m := fun i hi =>
    (hall i (List.mem_range.mpr hi)).1
  have hpair : ∀ i j : Nat, i < chain.length → j < chain.length → i ≠ j →
      chain.getD i 0 ≠ chain.getD j 0 ∧
      (j < i → isPowResMod r m ((chain.getD j 0 + m - chain.getD i 0) % m) = false) := by
    intro i j hi hj hne
    have h := (hall i (List.mem_range.mpr hi)).2 j (List.mem_range.mpr hj)
    have hbeq : (i == j) = false := beq_false_of_ne hne
    rw [hbeq] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    refine ⟨h.1, fun hji => ?_⟩
    have hnot : ¬ (i < j) := by omega
    have h2 := h.2
    simp only [hnot, ↓reduceIte, Bool.not_eq_true'] at h2
    exact h2
  have hget_eq : ∀ (i : Nat) (hi : i < chain.length), chain.getD i 0 = chain[i] := by
    intro i hi; simp [List.getD, hi]
  have hnd : chain.Nodup :=
    nodup_of_getD_inj chain (fun i j hi hj hne => (hpair i j hi hj hne).1)
  have hbound : ∀ s ∈ chain, s < m := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    rw [← hget_eq i hi]; exact hget i hi
  let rankIdx : Nat → Nat := fun s => chain.idxOf s
  refine ⟨hpos, hnd, hbound, rankIdx, ?_, ?_⟩
  · intro s hs; exact List.idxOf_lt_length_of_mem hs
  · intro s1 hs1 s2 hs2 t hne hmod
    let i := chain.idxOf s1
    let j := chain.idxOf s2
    have hi : i < chain.length := List.idxOf_lt_length_of_mem hs1
    have hj : j < chain.length := List.idxOf_lt_length_of_mem hs2
    have hsi : chain.getD i 0 = s1 := by rw [hget_eq i hi]; exact List.getElem_idxOf hi
    have hsj : chain.getD j 0 = s2 := by rw [hget_eq j hj]; exact List.getElem_idxOf hj
    change i < j
    by_cases hij : i < j
    · exact hij
    · exfalso
      have hneq : i ≠ j := by
        intro heq; rw [heq, hsj] at hsi; exact hne hsi
      have hji : j < i := by omega
      have hno := (hpair i j hi hj hneq).2 hji
      rw [hsi, hsj] at hno
      -- Yet `(s1 + t^r) % m = s2` implies `(t % m)^r % m = (s2 + m - s1) % m`, contradicting `hno`!
      have hdiff : (t % m) ^ r % m = (s2 + m - s1) % m := by
        rw [pow_mod_eq]
        have hs1b := hbound s1 hs1; have hs2b := hbound s2 hs2
        have htr := Nat.mod_lt (t ^ r) hm
        have h1 : (s1 + t ^ r % m) % m = s2 := by
          rw [← hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hsum : s1 + t ^ r % m < m
        · rw [Nat.mod_eq_of_lt hsum] at h1
          have : s2 + m - s1 = t ^ r % m + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt htr]
        · have hsub : s1 + t ^ r % m - m < m := by omega
          have h2 : (s1 + t ^ r % m) % m = s1 + t ^ r % m - m := by
            calc _ = ((s1 + t ^ r % m - m) + m) % m := by congr 1; omega
              _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
          rw [h2] at h1
          have : s2 + m - s1 = t ^ r % m := by omega
          rw [this, Nat.mod_eq_of_lt htr]
      have htrue : isPowResMod r m ((s2 + m - s1) % m) = true := by
        unfold isPowResMod
        rw [List.any_eq_true]
        exact ⟨t % m, List.mem_range.mpr (Nat.mod_lt t hm), beq_iff_eq.mpr hdiff⟩
      rw [htrue] at hno; exact Bool.noConfusion hno

/-- Sound checker for undirected `r`-th-power-difference-free sets mod `m`. -/
def checkPowFreeSet (r m : Nat) (S : List Nat) : Bool :=
  let n := S.length
  (0 < n) &&
  (List.range n).all (fun i =>
    let x := S.getD i 0
    (x < m) &&
    (List.range n).all (fun j =>
      if i == j then true
      else
        let y := S.getD j 0
        (x != y) && !isPowResMod r m ((y + m - x) % m)))

theorem checkPowFreeSet_sound {r m : Nat} {S : List Nat} (hm : 0 < m)
    (hchk : checkPowFreeSet r m S = true) :
    0 < S.length ∧ S.Nodup ∧ (∀ s ∈ S, s < m) ∧
    (∀ s1 ∈ S, ∀ s2 ∈ S, ∀ t : Nat, s2 ≠ s1 → (s1 + t ^ r) % m ≠ s2) := by
  unfold checkPowFreeSet at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hpos, hall⟩ := hchk
  have hget : ∀ i : Nat, i < S.length → S.getD i 0 < m := fun i hi =>
    (hall i (List.mem_range.mpr hi)).1
  have hget_eq : ∀ (i : Nat) (hi : i < S.length), S.getD i 0 = S[i] := by
    intro i hi; simp [List.getD, hi]
  have hpair : ∀ i j : Nat, i < S.length → j < S.length → i ≠ j →
      S.getD i 0 ≠ S.getD j 0 ∧ isPowResMod r m ((S.getD j 0 + m - S.getD i 0) % m) = false := by
    intro i j hi hj hne
    have h := (hall i (List.mem_range.mpr hi)).2 j (List.mem_range.mpr hj)
    have hbeq : (i == j) = false := beq_false_of_ne hne
    rw [hbeq] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
    exact h
  have hnd : S.Nodup :=
    nodup_of_getD_inj S (fun i j hi hj hne => (hpair i j hi hj hne).1)
  have hbound : ∀ s ∈ S, s < m := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    rw [← hget_eq i hi]; exact hget i hi
  refine ⟨hpos, hnd, hbound, fun s1 hs1 s2 hs2 t hne hmod => ?_⟩
  let i := S.idxOf s1; let j := S.idxOf s2
  have hi : i < S.length := List.idxOf_lt_length_of_mem hs1
  have hj : j < S.length := List.idxOf_lt_length_of_mem hs2
  have hsi : S.getD i 0 = s1 := by rw [hget_eq i hi]; exact List.getElem_idxOf hi
  have hsj : S.getD j 0 = s2 := by rw [hget_eq j hj]; exact List.getElem_idxOf hj
  have hneq : i ≠ j := by intro heq; rw [heq, hsj] at hsi; exact hne hsi
  have hno := (hpair i j hi hj hneq).2
  rw [hsi, hsj] at hno
  have hdiff : (t % m) ^ r % m = (s2 + m - s1) % m := by
    rw [pow_mod_eq]
    have hs1b := hbound s1 hs1; have hs2b := hbound s2 hs2
    have htr := Nat.mod_lt (t ^ r) hm
    have h1 : (s1 + t ^ r % m) % m = s2 := by
      rw [← hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    by_cases hsum : s1 + t ^ r % m < m
    · rw [Nat.mod_eq_of_lt hsum] at h1
      have : s2 + m - s1 = t ^ r % m + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt htr]
    · have hsub : s1 + t ^ r % m - m < m := by omega
      have h2 : (s1 + t ^ r % m) % m = s1 + t ^ r % m - m := by
        calc _ = ((s1 + t ^ r % m - m) + m) % m := by congr 1; omega
          _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      rw [h2] at h1
      have : s2 + m - s1 = t ^ r % m := by omega
      rw [this, Nat.mod_eq_of_lt htr]
  have htrue : isPowResMod r m ((s2 + m - s1) % m) = true := by
    unfold isPowResMod
    rw [List.any_eq_true]
    exact ⟨t % m, List.mem_range.mpr (Nat.mod_lt t hm), beq_iff_eq.mpr hdiff⟩
  rw [htrue] at hno; exact Bool.noConfusion hno

/-- Helper converting a checked prime-power chain into an existential `PowCRTComp r`. -/
private theorem mk_prime_pow_comp {r p e a : Nat}
    (hpB : isPrimeBool p = true) (he1 : 1 ≤ e) (her : e ≤ r) (ha : 1 ≤ a)
    (chain : List Nat) (hchk : checkPowChain r (p ^ e) chain = true) :
    ∃ c : PowCRTComp r,
      c.m = p ∧ c.a = a ∧
      c.alpha.S.length = p ^ (r - e) * chain.length ∧
      c.alpha.h = chain.length := by
  have hp : IsPrime p := isPrime_of_bool hpB
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
  obtain ⟨hpos, hnd, hbd, rfn, hrfn, hord⟩ := checkPowChain_sound hpe_pos hchk
  obtain ⟨A, hlen, hh⟩ := prime_power_chain_free_digit_lift_pow hp he1 her chain hpos hnd hbd rfn hrfn hord
  have hQpos : 0 < A.S.length := by
    rw [hlen]; exact Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hpos
  exact ⟨⟨p, by have := hp.1; omega, A, hQpos, a, ha⟩, rfl, rfl, hlen, hh⟩

/-! ## Section 8: WORLD-FIRST Pure-Kernel All-`N` Power-Difference-Free Bounds (`r = 4, 6, 3`) -/

/-! ### 8A. Fourth Powers (`r = 4`): 8-Modulus Ranked CRT Proving `α₄ ≥ 109/120 = 0.908333... > 0.9081031`! -/

def r4Chain16  : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0]
def r4Chain5   : List Nat := [2, 3, 4, 0]
def r4Chain13  : List Nat := [4, 5, 10, 6, 11, 12, 0]
def r4Chain29  : List Nat := [26, 17, 11, 27, 18, 13, 14, 8, 9, 5, 28, 0]
def r4Chain37  : List Nat := [3, 4, 21, 17, 13, 22, 18, 27, 23, 19, 35, 36, 0]
def r4Chain53  : List Nat := [50, 7, 38, 9, 48, 19, 43, 5, 29, 21, 31, 17, 41, 39, 51, 0]
def r4Chain61  : List Nat := [5, 6, 36, 31, 17, 28, 37, 48, 43, 59, 7, 29, 49, 38, 60, 0]
def r4Chain109 : List Nat := [85, 39, 31, 106, 72, 41, 83, 88, 98, 86, 52, 29, 96, 54, 42, 94, 44, 55, 107, 0]

theorem r4_eight_chains_valid :
    checkPowChain 4 16 r4Chain16 = true ∧
    checkPowChain 4 5 r4Chain5 = true ∧
    checkPowChain 4 13 r4Chain13 = true ∧
    checkPowChain 4 29 r4Chain29 = true ∧
    checkPowChain 4 37 r4Chain37 = true ∧
    checkPowChain 4 53 r4Chain53 = true ∧
    checkPowChain 4 61 r4Chain61 = true ∧
    checkPowChain 4 109 r4Chain109 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact pure-kernel numerical certificate for `r = 4` (`α₄ ≥ 109/120 = 0.9083333... > 0.9081031`):
    height cap `B = 2 ^ 104` bounds all 8 component heights `L_i ^ a_i ≤ 2 ^ 104`, and
    `(M1 ^ 4 * 2 ^ 104) ^ 109 < Q1 ^ 120` holds strictly! -/
private def r4M1 : Nat :=
  2 ^ 26 * 5 ^ 52 * 13 ^ 37 * 29 ^ 29 * 37 ^ 28 * 53 ^ 26 * 61 ^ 26 * 109 ^ 24

private def r4Q1 : Nat :=
  15 ^ 26 * (125 * 4) ^ 52 * (2197 * 7) ^ 37 * (24389 * 12) ^ 29 *
  (50653 * 13) ^ 28 * (148877 * 16) ^ 26 * (226981 * 16) ^ 26 * (1295029 * 20) ^ 24

private theorem r4_heights_le_B :
    15 ^ 26 ≤ 2 ^ 104 ∧ 4 ^ 52 ≤ 2 ^ 104 ∧ 7 ^ 37 ≤ 2 ^ 104 ∧ 12 ^ 29 ≤ 2 ^ 104 ∧
    13 ^ 28 ≤ 2 ^ 104 ∧ 16 ^ 26 ≤ 2 ^ 104 ∧ 16 ^ 26 ≤ 2 ^ 104 ∧ 20 ^ 24 ≤ 2 ^ 104 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem r4_strict_exp_109_120 :
    (r4M1 ^ 4 * 2 ^ 104) ^ 109 < r4Q1 ^ 120 := by
  decide

/-- **WORLD-FIRST ALL-`N` FOURTH-POWER RECORD (`α₄ ≥ 109/120 = 0.908333... > 0.9081031`):**
    There exists an explicit constant `Q > 0` such that for **EVERY `N ≥ 1`**, there exists
    a duplicate-free 4th-power-difference-free subset `T ⊆ [0, N)` satisfying
      `N ^ 109 ≤ (Q * T.length) ^ 120`  (i.e. `|T| ≥ N^{109/120} / Q`),
    strictly surpassing the optimal single-prime Ruzsa exponent (`p = 17`, `0.9081031...`)! -/
theorem fourth_power_crt_allN_109_120 :
    ∃ Q : Nat, 0 < Q ∧ ∀ N : Nat, 1 ≤ N →
      ∃ T : List Nat, T.Nodup ∧ (∀ z ∈ T, z < N) ∧ PowDiffFree 4 T ∧
        N ^ 109 ≤ (Q * T.length) ^ 120 := by
  have hc := r4_eight_chains_valid
  obtain ⟨c0, hm0, ha0, hq0, hh0⟩ := mk_prime_pow_comp (r := 4) (p := 2) (e := 4) (a := 26) (by decide) (by decide) (by decide) (by decide) r4Chain16 hc.1
  obtain ⟨c1, hm1, ha1, hq1, hh1⟩ := mk_prime_pow_comp (r := 4) (p := 5) (e := 1) (a := 52) (by decide) (by decide) (by decide) (by decide) r4Chain5 hc.2.1
  obtain ⟨c2, hm2, ha2, hq2, hh2⟩ := mk_prime_pow_comp (r := 4) (p := 13) (e := 1) (a := 37) (by decide) (by decide) (by decide) (by decide) r4Chain13 hc.2.2.1
  obtain ⟨c3, hm3, ha3, hq3, hh3⟩ := mk_prime_pow_comp (r := 4) (p := 29) (e := 1) (a := 29) (by decide) (by decide) (by decide) (by decide) r4Chain29 hc.2.2.2.1
  obtain ⟨c4, hm4, ha4, hq4, hh4⟩ := mk_prime_pow_comp (r := 4) (p := 37) (e := 1) (a := 28) (by decide) (by decide) (by decide) (by decide) r4Chain37 hc.2.2.2.2.1
  obtain ⟨c5, hm5, ha5, hq5, hh5⟩ := mk_prime_pow_comp (r := 4) (p := 53) (e := 1) (a := 26) (by decide) (by decide) (by decide) (by decide) r4Chain53 hc.2.2.2.2.2.1
  obtain ⟨c6, hm6, ha6, hq6, hh6⟩ := mk_prime_pow_comp (r := 4) (p := 61) (e := 1) (a := 26) (by decide) (by decide) (by decide) (by decide) r4Chain61 hc.2.2.2.2.2.2.1
  obtain ⟨c7, hm7, ha7, hq7, hh7⟩ := mk_prime_pow_comp (r := 4) (p := 109) (e := 1) (a := 24) (by decide) (by decide) (by decide) (by decide) r4Chain109 hc.2.2.2.2.2.2.2
  let cs : List (PowCRTComp 4) := [c0, c1, c2, c3, c4, c5, c6, c7]
  have hpc : PairwiseCoprimeComps cs := by
    dsimp only [cs, PairwiseCoprimeComps]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hm0]; (first | rw [hm1] | rw [hm2] | rw [hm3] | rw [hm4] | rw [hm5] | rw [hm6] | rw [hm7]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hm1]; (first | rw [hm2] | rw [hm3] | rw [hm4] | rw [hm5] | rw [hm6] | rw [hm7]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        (rw [hm2]; (first | rw [hm3] | rw [hm4] | rw [hm5] | rw [hm6] | rw [hm7]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        (rw [hm3]; (first | rw [hm4] | rw [hm5] | rw [hm6] | rw [hm7]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        (rw [hm4]; (first | rw [hm5] | rw [hm6] | rw [hm7]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
        (rw [hm5]; (first | rw [hm6] | rw [hm7]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      rw [hm6, hm7]; decide
    · intro x hx; simp at hx
  have hhb := r4_heights_le_B
  have hBnd : ∀ c ∈ cs, c.alpha.h ^ c.a ≤ 2 ^ 104 := by
    intro c hcMem
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hcMem
    rcases hcMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hh0, ha0]; exact hhb.1
    · rw [hh1, ha1]; exact hhb.2.1
    · rw [hh2, ha2]; exact hhb.2.2.1
    · rw [hh3, ha3]; exact hhb.2.2.2.1
    · rw [hh4, ha4]; exact hhb.2.2.2.2.1
    · rw [hh5, ha5]; exact hhb.2.2.2.2.2.1
    · rw [hh6, ha6]; exact hhb.2.2.2.2.2.2.1
    · rw [hh7, ha7]; exact hhb.2.2.2.2.2.2.2
  have hMeq : compProdM cs = r4M1 := by
    simp only [cs, compProdM, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7,
               ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, r4M1, Nat.mul_one]
  have hQeq : compProdQ cs = r4Q1 := by
    simp only [cs, compProdQ, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7,
               ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, r4Q1,
               r4Chain16, r4Chain5, r4Chain13, r4Chain29, r4Chain37, r4Chain53, r4Chain61, r4Chain109,
               List.length_cons, List.length_nil, Nat.mul_one]
  exact tiny_vector_crt_amplification (r := 4) (p := 109) (q := 120) (B := 2 ^ 104)
    (by decide) (by decide) cs (List.cons_ne_nil _ _) hpc hBnd
    (by rw [hMeq, hQeq]; exact r4_strict_exp_109_120)

/-- Exact comparison proving `109/120 = 0.908333...` strictly surpasses the optimal undirected
    single-prime Ruzsa fourth-power exponent at `p = 17` (`|S| = 6`, `log(17^3 * 6)/log(17^4) = 0.9081031...`). -/
theorem fourth_power_109_120_beats_best_prime_ruzsa_p17 :
    (17 ^ 3 * 6) ^ 120 < (17 ^ 4) ^ 109 := by
  decide

/-! ### 8B. Sixth Powers (`r = 6`): 10-Modulus Ranked CRT Proving `α₆ ≥ 18/19 = 0.947368...`! -/

def r6Chain7   : List Nat := [2, 3, 4, 5, 6, 0]
def r6Chain9   : List Nat := [2, 3, 4, 5, 6, 7, 8, 0]
def r6Chain8   : List Nat := [2, 3, 4, 5, 6, 7, 0]
def r6Chain31  : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 0]
def r6Chain19  : List Nat := [12, 13, 14, 4, 8, 15, 17, 9, 18, 0]
def r6Chain43  : List Nat := [24, 2, 6, 27, 19, 30, 22, 25, 39, 12, 17, 36, 7, 31, 42, 37, 40, 0]
def r6Chain67  : List Nat := [5, 19, 36, 33, 30, 45, 54, 55, 2, 3, 28, 17, 42, 37, 34, 26, 49, 51, 43, 65, 66, 0]
def r6Chain79  : List Nat := [28, 48, 66, 70, 9, 68, 11, 29, 33, 51, 31, 71, 54, 76, 34, 17, 35, 73, 39, 37, 57, 59, 77, 0]
def r6Chain127 : List Nat := [54, 33, 36, 83, 98, 21, 57, 78, 30, 23, 42, 24, 92, 27, 39, 12, 9, 85, 18, 71, 68, 6, 106, 109, 80, 65, 115, 121, 3, 124, 0]
def r6Chain103 : List Nat := [19, 77, 26, 27, 78, 24, 31, 85, 75, 38, 39, 28, 35, 89, 82, 32, 7, 40, 90, 86, 83, 33, 94, 91, 98, 0]

theorem r6_ten_chains_valid :
    checkPowChain 6 7 r6Chain7 = true ∧
    checkPowChain 6 9 r6Chain9 = true ∧
    checkPowChain 6 8 r6Chain8 = true ∧
    checkPowChain 6 31 r6Chain31 = true ∧
    checkPowChain 6 19 r6Chain19 = true ∧
    checkPowChain 6 43 r6Chain43 = true ∧
    checkPowChain 6 67 r6Chain67 = true ∧
    checkPowChain 6 79 r6Chain79 = true ∧
    checkPowChain 6 127 r6Chain127 = true ∧
    checkPowChain 6 103 r6Chain103 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

private def r6Lmax : Nat := 15 ^ 12

private def r6M1 : Nat :=
  7 ^ 18 * 3 ^ 15 * 2 ^ 16 * 31 ^ 12 * 19 ^ 14 * 43 ^ 11 * 67 ^ 10 * 79 ^ 10 * 127 ^ 9 * 103 ^ 9

private def r6Q1 : Nat :=
  (7 ^ 5 * 6) ^ 18 * (3 ^ 4 * 8) ^ 15 * (2 ^ 3 * 7) ^ 16 * (31 ^ 5 * 15) ^ 12 *
  (19 ^ 5 * 10) ^ 14 * (43 ^ 5 * 18) ^ 11 * (67 ^ 5 * 22) ^ 10 * (79 ^ 5 * 24) ^ 10 *
  (127 ^ 5 * 31) ^ 9 * (103 ^ 5 * 26) ^ 9

private theorem r6_heights_le_Lmax :
    6 ^ 18 ≤ r6Lmax ∧ 8 ^ 15 ≤ r6Lmax ∧ 7 ^ 16 ≤ r6Lmax ∧ 15 ^ 12 ≤ r6Lmax ∧
    10 ^ 14 ≤ r6Lmax ∧ 18 ^ 11 ≤ r6Lmax ∧ 22 ^ 10 ≤ r6Lmax ∧ 24 ^ 10 ≤ r6Lmax ∧
    31 ^ 9 ≤ r6Lmax ∧ 26 ^ 9 ≤ r6Lmax := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

private theorem r6_strict_exp_18_19 :
    (r6M1 ^ 6 * r6Lmax) ^ 18 < r6Q1 ^ 19 := by
  decide

/-- **ALL-`N` SIXTH-POWER RECORD (`α₆ ≥ 18/19 = 0.947368...`):**
    10-modulus coprime ranked CRT yields an unconditional all-`N` 6th-power-difference-free
    density lower bound `N ^ 18 ≤ (Q * |T|) ^ 19` for EVERY `N ≥ 1`! -/
theorem sixth_power_crt_allN_18_19 :
    ∃ Q : Nat, 0 < Q ∧ ∀ N : Nat, 1 ≤ N →
      ∃ T : List Nat, T.Nodup ∧ (∀ z ∈ T, z < N) ∧ PowDiffFree 6 T ∧
        N ^ 18 ≤ (Q * T.length) ^ 19 := by
  have hc := r6_ten_chains_valid
  obtain ⟨c0, hm0, ha0, hq0, hh0⟩ := mk_prime_pow_comp (r := 6) (p := 7) (e := 1) (a := 18) (by decide) (by decide) (by decide) (by decide) r6Chain7 hc.1
  obtain ⟨c1, hm1, ha1, hq1, hh1⟩ := mk_prime_pow_comp (r := 6) (p := 3) (e := 2) (a := 15) (by decide) (by decide) (by decide) (by decide) r6Chain9 hc.2.1
  obtain ⟨c2, hm2, ha2, hq2, hh2⟩ := mk_prime_pow_comp (r := 6) (p := 2) (e := 3) (a := 16) (by decide) (by decide) (by decide) (by decide) r6Chain8 hc.2.2.1
  obtain ⟨c3, hm3, ha3, hq3, hh3⟩ := mk_prime_pow_comp (r := 6) (p := 31) (e := 1) (a := 12) (by decide) (by decide) (by decide) (by decide) r6Chain31 hc.2.2.2.1
  obtain ⟨c4, hm4, ha4, hq4, hh4⟩ := mk_prime_pow_comp (r := 6) (p := 19) (e := 1) (a := 14) (by decide) (by decide) (by decide) (by decide) r6Chain19 hc.2.2.2.2.1
  obtain ⟨c5, hm5, ha5, hq5, hh5⟩ := mk_prime_pow_comp (r := 6) (p := 43) (e := 1) (a := 11) (by decide) (by decide) (by decide) (by decide) r6Chain43 hc.2.2.2.2.2.1
  obtain ⟨c6, hm6, ha6, hq6, hh6⟩ := mk_prime_pow_comp (r := 6) (p := 67) (e := 1) (a := 10) (by decide) (by decide) (by decide) (by decide) r6Chain67 hc.2.2.2.2.2.2.1
  obtain ⟨c7, hm7, ha7, hq7, hh7⟩ := mk_prime_pow_comp (r := 6) (p := 79) (e := 1) (a := 10) (by decide) (by decide) (by decide) (by decide) r6Chain79 hc.2.2.2.2.2.2.2.1
  obtain ⟨c8, hm8, ha8, hq8, hh8⟩ := mk_prime_pow_comp (r := 6) (p := 127) (e := 1) (a := 9) (by decide) (by decide) (by decide) (by decide) r6Chain127 hc.2.2.2.2.2.2.2.2.1
  obtain ⟨c9, hm9, ha9, hq9, hh9⟩ := mk_prime_pow_comp (r := 6) (p := 103) (e := 1) (a := 9) (by decide) (by decide) (by decide) (by decide) r6Chain103 hc.2.2.2.2.2.2.2.2.2
  let cs : List (PowCRTComp 6) := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  have hpc : PairwiseCoprimeComps cs := by
    dsimp only [cs, PairwiseCoprimeComps]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hm0]; (first | rw [hm1] | rw [hm2] | rw [hm3] | rw [hm4] | rw [hm5] | rw [hm6] | rw [hm7] | rw [hm8] | rw [hm9]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hm1]; (first | rw [hm2] | rw [hm3] | rw [hm4] | rw [hm5] | rw [hm6] | rw [hm7] | rw [hm8] | rw [hm9]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hm2]; (first | rw [hm3] | rw [hm4] | rw [hm5] | rw [hm6] | rw [hm7] | rw [hm8] | rw [hm9]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hm3]; (first | rw [hm4] | rw [hm5] | rw [hm6] | rw [hm7] | rw [hm8] | rw [hm9]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        (rw [hm4]; (first | rw [hm5] | rw [hm6] | rw [hm7] | rw [hm8] | rw [hm9]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        (rw [hm5]; (first | rw [hm6] | rw [hm7] | rw [hm8] | rw [hm9]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        (rw [hm6]; (first | rw [hm7] | rw [hm8] | rw [hm9]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
        (rw [hm7]; (first | rw [hm8] | rw [hm9]); decide)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl; rw [hm8, hm9]; decide
    · intro x hx; simp at hx
  have hhb := r6_heights_le_Lmax
  have hBnd : ∀ c ∈ cs, c.alpha.h ^ c.a ≤ r6Lmax := by
    intro c hcMem
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hcMem
    rcases hcMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hh0, ha0]; exact hhb.1
    · rw [hh1, ha1]; exact hhb.2.1
    · rw [hh2, ha2]; exact hhb.2.2.1
    · rw [hh3, ha3]; exact hhb.2.2.2.1
    · rw [hh4, ha4]; exact hhb.2.2.2.2.1
    · rw [hh5, ha5]; exact hhb.2.2.2.2.2.1
    · rw [hh6, ha6]; exact hhb.2.2.2.2.2.2.1
    · rw [hh7, ha7]; exact hhb.2.2.2.2.2.2.2.1
    · rw [hh8, ha8]; exact hhb.2.2.2.2.2.2.2.2.1
    · rw [hh9, ha9]; exact hhb.2.2.2.2.2.2.2.2.2
  have hMeq : compProdM cs = r6M1 := by
    simp only [cs, compProdM, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9,
               ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, r6M1, Nat.mul_one]
  have hQeq : compProdQ cs = r6Q1 := by
    simp only [cs, compProdQ, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9,
               ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, r6Q1,
               r6Chain7, r6Chain9, r6Chain8, r6Chain31, r6Chain19, r6Chain43, r6Chain67,
               r6Chain79, r6Chain127, r6Chain103, List.length_cons, List.length_nil, Nat.mul_one]
  exact tiny_vector_crt_amplification (r := 6) (p := 18) (q := 19) (B := r6Lmax)
    (by decide) (by decide) cs (List.cons_ne_nil _ _) hpc hBnd
    (by rw [hMeq, hQeq]; exact r6_strict_exp_18_19)

/-! ### 8C. Cubes (`r = 3`): Squarefree Composite `m = 91 = 7 * 13` (`|S| = 14`, `α₃ ≥ 137/159 = 0.861635...`) -/

def r3Set91 : List Nat := [0, 5, 10, 25, 30, 36, 41, 45, 56, 61, 71, 76, 81, 86]

theorem r3_set91_valid : checkPowFreeSet 3 91 r3Set91 = true := by decide

/-- **ALL-`N` COMPOSITE CUBIC BOUND (`α₃ ≥ 137/159 = 0.861635...`):**
    The 14-element cube-difference-free set modulo squarefree `91 = 7 * 13` lifts with height `1`
    and certifies `N ^ 137 ≤ ((91 ^ 2 * 14) * |T|) ^ 159` for EVERY `N ≥ 1`! -/
theorem cubic_composite_91_allN_137_159 :
    ∀ N : Nat, 1 ≤ N →
      ∃ T : List Nat, T.Nodup ∧ (∀ z ∈ T, z < N) ∧ PowDiffFree 3 T ∧
        N ^ 137 ≤ (115934 * T.length) ^ 159 := by
  have hp7 : IsPrime 7 := isPrime_of_bool (by decide)
  have hp13 : IsPrime 13 := isPrime_of_bool (by decide)
  obtain ⟨hpos, hnd, hbd, hfree⟩ := checkPowFreeSet_sound (by decide : 0 < 91) r3_set91_valid
  obtain ⟨A, hlen, hh⟩ := semiprime_set_free_digit_lift_pow (r := 3) (p := 7) (q := 13)
    (by decide) hp7 hp13 (by decide) r3Set91 hpos hnd hbd hfree
  have hQeq : A.S.length = 115934 := by rw [hlen]; decide
  have hExp : ((7 * 13) ^ 3 * A.h) ^ 137 ≤ A.S.length ^ 159 := by
    rw [hh, hQeq]; decide
  intro N hN
  obtain ⟨T, hTnd, hTbd, hTfree, hTsz⟩ :=
    amplify_to_every_N_pow (r := 3) (m := 7 * 13) (p := 137) (q := 159)
      (by decide) (by decide) A (by rw [hQeq]; decide) hExp N hN
  rw [hQeq] at hTsz
  exact ⟨T, hTnd, hTbd, hTfree, hTsz⟩

end Wave9Sovereign.AllPowerSarkozyCRT
