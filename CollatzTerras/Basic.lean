/-
  The Terras map T(n) = n/2 (n even), (3n+1)/2 (n odd), and its basic structure.

    1. `two_mul_T`                : 2·T(m) = m (m even) or 3m+1 (m odd)
    2. `affine_formula`           : 2^k · T^k(n) = 3^{#odd steps} · n + ρ with ρ ∈ ℕ
    3. `terras_modEq`             : same parities in k steps ⇔ n ≡ m [MOD 2^k]   (Terras 1976)
    4. `terras_bijective`         : the parity vector is a bijection Fin (2^k) → (Fin k → Bool)
    5. `mul_logb_ne_int`          : k·log₂3 is never an integer for k > 0
    6. `first_crossing_envelope`  : envelope Z_k for a first crossing of k·log₂3
-/
module

public import Mathlib

@[expose] public section

namespace Collatz

/-- The Terras map: T(n) = n/2 if n is even, (3n+1)/2 if n is odd. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

lemma two_mul_T (m : ℕ) : 2 * T m = if m % 2 = 0 then m else 3 * m + 1 := by
  unfold T; split <;> omega

/-! ## 1. Affine formula -/

/-- Number of odd steps among the first k. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddCount k n + if (T^[k] n) % 2 = 0 then 0 else 1

/-- Terras affine formula: 2^k · T^k(n) = 3^{#odd steps} · n + ρ with ρ ≥ 0. -/
theorem affine_formula (k n : ℕ) :
    ∃ ρ : ℕ, 2 ^ k * (T^[k] n) = 3 ^ (oddCount k n) * n + ρ := by
  induction k with
  | zero => exact ⟨0, by simp [oddCount]⟩
  | succ k ih =>
    obtain ⟨ρ, hρ⟩ := ih
    set m := T^[k] n with hm
    have h2 := two_mul_T m
    rw [Function.iterate_succ_apply', ← hm]
    simp only [oddCount, ← hm]
    split_ifs at h2 ⊢ with hpar
    · refine ⟨ρ, ?_⟩
      calc 2 ^ (k + 1) * T m = 2 ^ k * (2 * T m) := by ring
        _ = 2 ^ k * m := by rw [h2]
        _ = 3 ^ (oddCount k n + 0) * n + ρ := by simpa using hρ
    · refine ⟨3 * ρ + 2 ^ k, ?_⟩
      calc 2 ^ (k + 1) * T m = 2 ^ k * (2 * T m) := by ring
        _ = 3 * (2 ^ k * m) + 2 ^ k := by rw [h2]; ring
        _ = 3 ^ (oddCount k n + 1) * n + (3 * ρ + 2 ^ k) := by rw [hρ]; ring

/-! ## 2. Terras theorem -/

/-- n and m have the same parities in the first k steps. -/
def samePar (k n m : ℕ) : Prop := ∀ i < k, (T^[i] n) % 2 = (T^[i] m) % 2

lemma samePar_succ (k n m : ℕ) :
    samePar (k + 1) n m ↔ n % 2 = m % 2 ∧ samePar k (T n) (T m) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
    simpa [Function.iterate_succ_apply] using h (i + 1) (by omega)
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i => simpa [Function.iterate_succ_apply] using h i (by omega)

lemma coprime_three_pow_two (k : ℕ) : Nat.gcd (2 ^ k) 3 = 1 :=
  Nat.Coprime.pow_left k (by decide)

/-- Key step: congruence mod 2^{k+1} ⇔ same parity and congruent images mod 2^k. -/
lemma modEq_succ_iff (k n m : ℕ) :
    n ≡ m [MOD 2 ^ (k + 1)] ↔ n % 2 = m % 2 ∧ T n ≡ T m [MOD 2 ^ k] := by
  have hn := two_mul_T n
  have hm := two_mul_T m
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  constructor
  · intro h
    have hpar : n % 2 = m % 2 := by
      have := (Nat.ModEq.of_mul_right (2 ^ k) (hpow ▸ h))
      exact this
    refine ⟨hpar, ?_⟩
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by norm_num)
    rw [← hpow, hn, hm]
    split_ifs with h1 h2 h2
    · exact h
    · omega
    · omega
    · exact Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 3 h)
  · rintro ⟨hpar, h⟩
    have h2 : 2 * T n ≡ 2 * T m [MOD 2 ^ (k + 1)] := hpow ▸ Nat.ModEq.mul_left' 2 h
    rw [hn, hm] at h2
    split_ifs at h2 with h1 h3 h3
    · exact h2
    · omega
    · omega
    · exact Nat.ModEq.cancel_left_of_coprime (coprime_three_pow_two (k + 1))
        (Nat.ModEq.add_right_cancel' 1 h2)

/-- **Terras (1976).** Same parities in the first k steps ⇔ n ≡ m [MOD 2^k]. -/
theorem terras_modEq (k : ℕ) : ∀ n m : ℕ, samePar k n m ↔ n ≡ m [MOD 2 ^ k] := by
  induction k with
  | zero => intro n m; simp [samePar, Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    intro n m
    rw [samePar_succ, modEq_succ_iff, ih]

/-- Parity vector of length k. -/
def parityVec (k n : ℕ) : Fin k → Bool := fun i => decide ((T^[i.val] n) % 2 = 1)

lemma parityVec_eq_iff (k n m : ℕ) : parityVec k n = parityVec k m ↔ samePar k n m := by
  constructor
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simp only [parityVec, decide_eq_decide] at this
    omega
  · intro h
    funext i
    simp only [parityVec, decide_eq_decide]
    have := h i.val i.isLt
    omega

/-- Corollary: the parity vector is a bijection ℤ/2^k → {0,1}^k. -/
theorem terras_bijective (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => parityVec k r.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r s hrs => ?_, by simp⟩
  have h := (terras_modEq k r.val s.val).mp ((parityVec_eq_iff k _ _).mp hrs)
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h r.isLt s.isLt)

/-! ## 3. Envelope of a first crossing -/

noncomputable def α : ℝ := Real.logb 2 3

lemma α_pos : 0 < α := Real.logb_pos (by norm_num) (by norm_num)

/-- k·log₂3 is not an integer for k > 0 (because 3^k ≠ 2^p). -/
lemma mul_logb_ne_int (k : ℕ) (hk : 0 < k) (p : ℤ) : (k : ℝ) * α ≠ p := by
  intro h
  have hp : 0 < p := by
    have : (0 : ℝ) < k * α := mul_pos (by exact_mod_cast hk) α_pos
    exact_mod_cast h ▸ this
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, by omega⟩
  have hlog : Real.log ((3 : ℝ) ^ k) = Real.log ((2 : ℝ) ^ q) := by
    rw [Real.log_pow, Real.log_pow]
    have h' : (k : ℝ) * (Real.log 3 / Real.log 2) = q := by
      simpa [α, Real.logb] using h
    have hl2 : Real.log 2 ≠ 0 := by positivity
    field_simp at h'
    linarith
  have hreal : (3 : ℝ) ^ k = (2 : ℝ) ^ q :=
    Real.log_injOn_pos (by simp) (by simp) hlog
  have hnat : 3 ^ k = 2 ^ q := by exact_mod_cast hreal
  have hq : q ≠ 0 := by rintro rfl; simp at hp
  have hodd : Odd (3 ^ k) := Odd.pow (by decide)
  have heven : Even (2 ^ q) := (Nat.even_pow' hq).mpr (by decide)
  rw [hnat] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- The envelope Z_k = (Σ_{i<k} 2^{−{iα}}) / (3(2^{⌈kα⌉−kα} − 1)). -/
noncomputable def Z (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, (2 : ℝ) ^ (-(Int.fract (i * α)))) /
    (3 * ((2 : ℝ) ^ ((⌈(k : ℝ) * α⌉ : ℝ) - k * α) - 1))

/-- **First-crossing envelope.** If A_i < iα for 0 < i < k (no crossing yet) and A_k > kα
    (crossing at k), then z = (1/3)·Σ_{i<k} 2^{D_i} / (2^{D_k} − 1) ≤ Z_k, where D_i = A_i − iα. -/
theorem first_crossing_envelope (k : ℕ) (hk : 0 < k) (A : ℕ → ℤ) (hA0 : A 0 = 0)
    (hpre : ∀ i, 0 < i → i < k → (A i : ℝ) < i * α)
    (hcross : (k : ℝ) * α < A k) :
    (∑ i ∈ Finset.range k, (2 : ℝ) ^ ((A i : ℝ) - i * α)) /
      (3 * ((2 : ℝ) ^ ((A k : ℝ) - k * α) - 1)) ≤ Z k := by
  -- numerator: D_i ≤ -{iα}
  have hnum : ∑ i ∈ Finset.range k, (2 : ℝ) ^ ((A i : ℝ) - i * α) ≤
      ∑ i ∈ Finset.range k, (2 : ℝ) ^ (-(Int.fract (i * α))) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [hA0]
    · have hlt := hpre i hi0 (Finset.mem_range.mp hi)
      have hfl : A i ≤ ⌊(i : ℝ) * α⌋ := Int.le_floor.mpr hlt.le
      have hfl' : (A i : ℝ) ≤ ⌊(i : ℝ) * α⌋ := by exact_mod_cast hfl
      rw [Int.fract]
      linarith
  -- denominator: D_k ≥ δ_k > 0
  have hceil : ⌈(k : ℝ) * α⌉ ≤ A k := Int.ceil_le.mpr hcross.le
  have hceil' : ((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) ≤ A k := by exact_mod_cast hceil
  have hδ : 0 < ((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α := by
    have hle : (k : ℝ) * α ≤ ⌈(k : ℝ) * α⌉ := Int.le_ceil _
    have hne : (k : ℝ) * α ≠ ⌈(k : ℝ) * α⌉ := mul_logb_ne_int k hk _
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hden_pos : 0 < 3 * ((2 : ℝ) ^ (((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α) - 1) := by
    have : 1 < (2 : ℝ) ^ (((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α) :=
      Real.one_lt_rpow (by norm_num) hδ
    linarith
  have hden_le : 3 * ((2 : ℝ) ^ (((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α) - 1) ≤
      3 * ((2 : ℝ) ^ ((A k : ℝ) - k * α) - 1) := by
    have : (2 : ℝ) ^ (((⌈(k : ℝ) * α⌉ : ℤ) : ℝ) - k * α) ≤ (2 : ℝ) ^ ((A k : ℝ) - k * α) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hnum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, (2 : ℝ) ^ (-(Int.fract (i * α))) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  unfold Z
  exact div_le_div₀ hnum_nonneg hnum hden_pos hden_le

end Collatz
