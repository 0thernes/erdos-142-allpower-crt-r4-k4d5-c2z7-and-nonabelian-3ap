-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Wave9Sovereign.Core — Shared Zero-Mathlib Number Theory, CRT, Powering & Range Helpers

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
Provides:
1. Modular arithmetic helpers (`add_mod_left_eq`, `mul_mod_left_eq`, `mul_mod_right_eq`).
2. Extended Euclidean algorithm (`extGcd`, `extGcd_spec`), modular inverse (`exists_mod_inv`),
   and explicit Chinese Remainder Theorem pairing (`crtPair`, `crtPair_lt`, `crtPair_mod_left`,
   `crtPair_mod_right`).
3. Elementary primality (`IsPrime`), general all-power divisibility cancellation
   (`dvd_of_pow_dvd_pow` : `m^r ∣ t^r → m ∣ t`), prime-power radical cancellation
   (`prime_dvd_of_prime_pow_dvd_pow`), and semiprime radical cancellation
   (`semiprime_dvd_of_dvd_pow`).
4. Pure-`Nat` exponential domination (`exp_beats_const_nat`, ZERO `Real`).
5. Balanced binary divide-and-conquer range checker (`allPow2`, `allPow2_spec`) for fast
   pure-kernel checking of finite tables without deep call stacks.
-/

namespace Wave9Sovereign

/-! ## Section 1: Elementary Modular Arithmetic Helpers -/

theorem add_mod_left_eq (a c b : Nat) : (a + c) % b = (a % b + c) % b := by
  calc (a + c) % b = (a % b + c % b) % b := Nat.add_mod a c b
    _ = ((a % b) % b + c % b) % b := by rw [Nat.mod_mod]
    _ = (a % b + c) % b := (Nat.add_mod (a % b) c b).symm

theorem mul_mod_left_eq (a c b : Nat) : (a * c) % b = (a % b * c) % b := by
  calc (a * c) % b = (a % b * (c % b)) % b := Nat.mul_mod a c b
    _ = ((a % b) % b * (c % b)) % b := by rw [Nat.mod_mod]
    _ = (a % b * c) % b := (Nat.mul_mod (a % b) c b).symm

theorem mul_mod_right_eq (a c b : Nat) : (a * c) % b = (a * (c % b)) % b := by
  rw [Nat.mul_comm a c, mul_mod_left_eq, Nat.mul_comm]

theorem pow_mod_eq (t r m : Nat) : (t % m) ^ r % m = t ^ r % m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

/-! ## Section 2: Extended Euclidean Algorithm & Explicit CRT Pairing -/

def extGcd (a : Nat) : Nat → Int × Int
  | 0 => (1, 0)
  | b' + 1 =>
    let b := b' + 1
    let res := extGcd b (a % b)
    (res.2, res.1 - ((a / b : Nat) : Int) * res.2)
termination_by b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b')

theorem extGcd_spec (a : Nat) : ∀ b : Nat,
    ((Nat.gcd a b : Nat) : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2
  | 0 => by simp [extGcd]
  | b' + 1 => by
    let b := b' + 1
    have hlt : a % b < b := Nat.mod_lt a (Nat.succ_pos b')
    have ih := extGcd_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
    have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
      have h := Nat.div_add_mod a b
      omega
    have heq : extGcd a (b' + 1) =
        ((extGcd b (a % b)).2, (extGcd b (a % b)).1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2) := by
      simp [extGcd, b]
    rw [heq]
    dsimp only
    change ((Nat.gcd a b : Nat) : Int) = _
    rw [hgcd, ih, hdiv]
    grind
termination_by b => b
decreasing_by
  exact hlt

theorem exists_mod_inv {a b : Nat} (hb : 1 < b) (hcop : Nat.gcd a b = 1) :
    ∃ u : Nat, u < b ∧ (a * u) % b = 1 := by
  have hbez := extGcd_spec a b
  rw [hcop] at hbez
  have hbI : (0 : Int) < (b : Int) := by omega
  let uInt : Int := (extGcd a b).1 % (b : Int)
  have hu_nn : (0 : Int) ≤ uInt := Int.emod_nonneg _ (by omega)
  have hu_lt : uInt < (b : Int) := Int.emod_lt_of_pos _ hbI
  refine ⟨uInt.toNat, by omega, ?_⟩
  have hucast : (uInt.toNat : Int) = uInt := Int.toNat_of_nonneg hu_nn
  have hmodI : (((a * uInt.toNat) % b : Nat) : Int) = 1 := by
    rw [Int.natCast_emod, Int.natCast_mul, hucast]
    have h1 : ((a : Int) * ((extGcd a b).1 % (b : Int))) % (b : Int) =
        ((a : Int) * (extGcd a b).1) % (b : Int) := by
      rw [Int.mul_emod, Int.mul_emod (a : Int) ((extGcd a b).1), Int.emod_emod]
    rw [h1]
    have h2 : (a : Int) * (extGcd a b).1 = 1 + (b : Int) * (-(extGcd a b).2) := by
      have h1cast : ((1 : Nat) : Int) = 1 := rfl
      rw [h1cast] at hbez
      grind
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Explicit CRT bijection map reconstructing `z < b1 * b2` with `z % b1 = x` and `z % b2 = y`. -/
def crtPair (b1 b2 u x y : Nat) : Nat :=
  let t := ((y + b2 - x % b2) * u) % b2
  x + b1 * t

theorem crtPair_lt {b1 b2 u x y : Nat} (hb2 : 0 < b2) (hx : x < b1) :
    crtPair b1 b2 u x y < b1 * b2 := by
  unfold crtPair; dsimp only
  have ht : ((y + b2 - x % b2) * u) % b2 < b2 := Nat.mod_lt _ hb2
  have h1 : b1 * (((y + b2 - x % b2) * u) % b2) + b1 ≤ b1 * b2 := by
    have : ((y + b2 - x % b2) * u) % b2 + 1 ≤ b2 := ht
    have h := Nat.mul_le_mul_left b1 this
    rw [Nat.mul_add, Nat.mul_one] at h; exact h
  omega

theorem crtPair_mod_left {b1 b2 u x y : Nat} (hx : x < b1) :
    crtPair b1 b2 u x y % b1 = x := by
  unfold crtPair; dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem crtPair_mod_right {b1 b2 u x y : Nat} (hb2 : 1 < b2) (hinv : (b1 * u) % b2 = 1)
    (hy : y < b2) : crtPair b1 b2 u x y % b2 = y := by
  unfold crtPair; dsimp only
  have hx2 : x % b2 < b2 := Nat.mod_lt x (by omega)
  let d := y + b2 - x % b2
  have h1 : (b1 * ((d * u) % b2)) % b2 = (((b1 * u) % b2) * d) % b2 := by
    have ha : (b1 * ((d * u) % b2)) % b2 = (b1 * (d * u)) % b2 := (mul_mod_right_eq b1 (d * u) b2).symm
    have hb : b1 * (d * u) = (b1 * u) * d := by rw [Nat.mul_comm d u, Nat.mul_assoc]
    have hc : ((b1 * u) * d) % b2 = (((b1 * u) % b2) * d) % b2 := mul_mod_left_eq (b1 * u) d b2
    rw [ha, hb, hc]
  have hstep : (x + b1 * ((d * u) % b2)) % b2 = (x % b2 + (((b1 * u) % b2) * d)) % b2 := by
    rw [Nat.add_mod, h1, ← Nat.add_mod, add_mod_left_eq]
  rw [hstep, hinv, Nat.one_mul]
  have hadd : x % b2 + d = y + b2 := by dsimp only [d]; omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-! ## Section 3: Primality, Squarefreeness & All-Power Divisibility Cancellation -/

/-- Elementary primality (`p ≥ 2` and only divisors `1` and `p`). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Elementary Euclid's lemma (zero Mathlib). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgd with h1 | hp_eq
  · right
    exact Nat.Coprime.dvd_of_dvd_mul_left h1 h
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_of_dvd_pow {p t r : Nat} (hp : IsPrime p) (h : p ∣ t ^ r) : p ∣ t := by
  induction r with
  | zero =>
    simp at h
    have := hp.1; omega
  | succ r ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

/-- Decidable brute-force primality verifier (sound for every `p ≥ 2`). -/
def isPrimeBool (p : Nat) : Bool :=
  (2 ≤ p) && (List.range p).all (fun d => if d < 2 then true else p % d != 0)

theorem isPrime_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun d hd => ?_⟩
  have hpos : 0 < p := by omega
  have hd_le : d ≤ p := Nat.le_of_dvd hpos hd
  by_cases hdp : d = p
  · exact Or.inr hdp
  · by_cases hd0 : d = 0
    · subst hd0; simp at hd; omega
    · by_cases hd1 : d = 1
      · exact Or.inl hd1
      · exfalso
        have hmem : d ∈ List.range p := List.mem_range.mpr (by omega)
        have hchk := h.2 d hmem
        have hnotlt : ¬ (d < 2) := by omega
        simp only [hnotlt, ite_false, bne_iff_ne, ne_eq] at hchk
        exact hchk (Nat.mod_eq_zero_of_dvd hd)

/-- General all-power divisibility cancellation: for ANY `r ≥ 1` and `m, t : Nat`,
    `m ^ r ∣ t ^ r → m ∣ t`! (Pure elementary `Nat.gcd` proof, zero Mathlib.) -/
theorem dvd_of_pow_dvd_pow {m t r : Nat} (hr : 1 ≤ r) (h : m ^ r ∣ t ^ r) : m ∣ t := by
  by_cases hm : m = 0
  · subst hm
    have h0 : 0 ^ r = 0 := Nat.zero_pow (by omega)
    rw [h0] at h
    have ht0 : t ^ r = 0 := Nat.eq_zero_of_zero_dvd h
    have : t = 0 := by
      cases Nat.eq_zero_or_pos t with
      | inl hz => exact hz
      | inr hp => exfalso; have := Nat.pow_pos hp (n := r); omega
    subst this; exact Nat.dvd_refl 0
  · let g := Nat.gcd m t
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t (Nat.pos_of_ne_zero hm)
    obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m t
    obtain ⟨t', ht'⟩ := Nat.gcd_dvd_right m t
    have hcop : Nat.gcd m' t' = 1 := by
      have h1 : g * Nat.gcd m' t' = Nat.gcd (g * m') (g * t') := (Nat.gcd_mul_left g m' t').symm
      rw [← hm', ← ht'] at h1
      have h2 : g * Nat.gcd m' t' = g * 1 := by rw [Nat.mul_one]; exact h1
      exact Nat.eq_of_mul_eq_mul_left hg_pos h2
    obtain ⟨k, hk⟩ := h
    have hmul : g ^ r * (m' ^ r * k) = g ^ r * t' ^ r := by
      calc g ^ r * (m' ^ r * k) = (g ^ r * m' ^ r) * k := (Nat.mul_assoc _ _ _).symm
        _ = (g * m') ^ r * k := by rw [← Nat.mul_pow]
        _ = m ^ r * k := by rw [← hm']
        _ = t ^ r := hk.symm
        _ = (g * t') ^ r := by rw [ht']
        _ = g ^ r * t' ^ r := Nat.mul_pow g t' r
    have hred : m' ^ r * k = t' ^ r :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) hmul
    have hdvd_pow : m' ∣ t' ^ r := by
      cases r with
      | zero => omega
      | succ r' =>
        rw [Nat.pow_succ] at hred
        exact ⟨m' ^ r' * k, by rw [← hred]; grind⟩
    have hcop_pow : ∀ s : Nat, Nat.gcd m' (t' ^ s) = 1 := by
      intro s; induction s with
      | zero => simp
      | succ s ih =>
        rw [Nat.pow_succ]
        exact Nat.Coprime.mul_right ih hcop
    have hm1 : m' ∣ 1 := by
      have hgcd : m' ∣ Nat.gcd m' (t' ^ r) := Nat.dvd_gcd (Nat.dvd_refl m') hdvd_pow
      rw [hcop_pow r] at hgcd; exact hgcd
    have hm'1 : m' = 1 := Nat.eq_one_of_dvd_one hm1
    rw [hm', hm'1, Nat.mul_one]; exact Nat.gcd_dvd_right m t

/-- Radical property for prime powers `p^e` (`e ≥ 1`): if `p^e ∣ t^r`, then `p ∣ t` (hence `p^r ∣ t^r`). -/
theorem prime_dvd_of_prime_pow_dvd_pow {p e t r : Nat} (hp : IsPrime p) (he : 1 ≤ e)
    (h : p ^ e ∣ t ^ r) : p ∣ t := by
  have hp_dvd : p ∣ p ^ e := by
    cases e with
    | zero => omega
    | succ e' => rw [Nat.pow_succ]; exact ⟨p ^ e', Nat.mul_comm _ _⟩
  exact prime_dvd_of_dvd_pow hp (Nat.dvd_trans hp_dvd h)

/-- Radical property for coprime product of two distinct primes `p * q`:
    if `p * q ∣ t ^ r`, then `p * q ∣ t` (hence `(p * q) ^ r ∣ t ^ r`). -/
theorem semiprime_dvd_of_dvd_pow {p q t r : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hcop : Nat.gcd p q = 1) (h : p * q ∣ t ^ r) : p * q ∣ t := by
  have hp_t : p ∣ t := prime_dvd_of_dvd_pow hp (Nat.dvd_trans ⟨q, rfl⟩ h)
  have hq_t : q ∣ t := prime_dvd_of_dvd_pow hq (Nat.dvd_trans ⟨p, Nat.mul_comm p q⟩ h)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hp_t hq_t

/-- General `Coprime.pow_left` / `pow_right` closure for `Nat.gcd`. -/
theorem gcd_pow_left {a b : Nat} (h : Nat.gcd a b = 1) (k : Nat) : Nat.gcd (a ^ k) b = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left ih h

theorem gcd_pow_both {a b : Nat} (h : Nat.gcd a b = 1) (j k : Nat) : Nat.gcd (a ^ j) (b ^ k) = 1 := by
  have h1 : Nat.gcd (a ^ j) b = 1 := gcd_pow_left h j
  rw [Nat.gcd_comm]
  exact gcd_pow_left (by rw [Nat.gcd_comm]; exact h1) k

/-! ## Section 4: Pure-`Nat` Exponential Domination (ZERO `Real`) -/

/-- Exact pure-`Nat` exponential domination: for every `0 < u < v` and every `C : Nat`,
    there exists `t ≥ 1` such that `C * u ^ t ≤ v ^ t`. -/
theorem exp_beats_const_nat (u v C : Nat) (hu : 0 < u) (huv : u < v) :
    ∃ t : Nat, 1 ≤ t ∧ C * u ^ t ≤ v ^ t := by
  have hbernoulli : ∀ k : Nat, u ^ k + k * u ^ (k - 1) ≤ (u + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have h1 : (u + 1) ^ (k + 2) = (u + 1) ^ (k + 1) * (u + 1) := Nat.pow_succ _ _
        rw [h1]
        have h2 := Nat.mul_le_mul_right (u + 1) ih
        have hpow_k1 : u ^ (k + 1) = u ^ k * u := Nat.pow_succ u k
        have hpow_k2 : u ^ (k + 2) = u ^ (k + 1) * u := Nat.pow_succ u (k + 1)
        have hstep : u ^ (k + 2) + (k + 2) * u ^ (k + 1) ≤
            (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) := by
          have heq : (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) =
              u ^ (k + 2) + (k + 2) * u ^ (k + 1) + (k + 1) * u ^ k := by
            rw [hpow_k2, hpow_k1]; grind
          omega
        exact Nat.le_trans hstep h2
  have hdouble : 2 * u ^ u ≤ v ^ u := by
    have hb := hbernoulli u
    have heq : u * u ^ (u - 1) = u ^ u := by
      cases u with
      | zero => omega
      | succ u' => rw [Nat.pow_succ, Nat.mul_comm]; rfl
    rw [heq] at hb
    have h2 : 2 * u ^ u ≤ (u + 1) ^ u := by omega
    exact Nat.le_trans h2 (Nat.pow_le_pow_left huv u)
  have hlin : ∀ n : Nat, n < 2 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Nat.pow_succ]; omega
  let m := C + 1
  refine ⟨u * m, Nat.mul_pos hu (by omega), ?_⟩
  have hCm : C ≤ 2 ^ m := Nat.le_trans (by omega : C ≤ m) (Nat.le_of_lt (hlin m))
  calc C * u ^ (u * m)
      ≤ 2 ^ m * u ^ (u * m) := Nat.mul_le_mul_right _ hCm
    _ = 2 ^ m * (u ^ u) ^ m := by rw [Nat.pow_mul]
    _ = (2 * u ^ u) ^ m := (Nat.mul_pow 2 (u ^ u) m).symm
    _ ≤ (v ^ u) ^ m := Nat.pow_le_pow_left hdouble m
    _ = v ^ (u * m) := (Nat.pow_mul v u m).symm

/-! ## Section 5: Balanced Binary Range Checker (Stack-Safe Pure-Kernel Verification) -/

/-- Check `f i = true` on `[lo, lo + 2^depth)` via balanced binary splitting (`depth ≤ 16`). -/
def allPow2 (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => f lo
  | d + 1 => allPow2 f lo d && allPow2 f (lo + 2 ^ d) d

theorem allPow2_spec (f : Nat → Bool) :
    ∀ (d lo : Nat), allPow2 f lo d = true → ∀ i : Nat, lo ≤ i → i < lo + 2 ^ d → f i = true
  | 0, lo, h, i, hlo, hhi => by
    simp only [allPow2, Nat.pow_zero] at h hhi
    have : i = lo := by omega
    subst this; exact h
  | d + 1, lo, h, i, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlt : i < lo + 2 ^ d
    · exact allPow2_spec f d lo h.1 i hlo hlt
    · exact allPow2_spec f d (lo + 2 ^ d) h.2 i (by omega) (by omega)

end Wave9Sovereign
