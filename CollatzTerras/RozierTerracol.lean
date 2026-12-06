/-
  Rozier–Terracol (arXiv:2502.00948) and Legendre's criterion, abstract form (no dynamics):
  the inequalities behind Theorem 4.2 and Corollaries 4.3–4.4, and the corollary
  "the first crossing of a large orbit gives a convergent of log₂3".
-/
module

public import CollatzTerras.Basic

@[expose] public section

namespace Collatz

open Finset

/-- Unweighted AM–GM: ∏ z ≤ (Σ z / |s|)^{|s|}. -/
lemma amgm_prod {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) z (fun _ _ => zero_le_one)
    (by simpa using hcard) hz
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  have hp : 0 ≤ ∏ i ∈ s, z i := prod_nonneg hz
  calc ∏ i ∈ s, z i = ((∏ i ∈ s, z i) ^ ((s.card : ℝ)⁻¹)) ^ s.card :=
        (Real.rpow_inv_natCast_pow hp hs.card_pos.ne').symm
    _ ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card :=
        pow_le_pow_left₀ (Real.rpow_nonneg hp _) h _

/-- **R–T Theorem 4.2 / Corollary 4.3 (core).** If 2^j ≤ 3^q ∏ (1 + 1/(3 m_i)) (which holds for every
    paradoxical sequence, m_i being its odd terms), then 2^j ≤ (3 + S/q)^q with S = Σ 1/m_i;
    i.e. S/q is the reciprocal of the harmonic mean h. -/
theorem rt_cor43 {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (m : ι → ℝ) (hm : ∀ i ∈ s, 0 < m i)
    (j : ℕ) (h : (2 : ℝ) ^ j ≤ 3 ^ s.card * ∏ i ∈ s, (1 + 1 / (3 * m i))) :
    (2 : ℝ) ^ j ≤ (3 + (∑ i ∈ s, 1 / m i) / s.card) ^ s.card := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hprod := amgm_prod s hs (fun i => 1 + 1 / (3 * m i))
    (fun i hi => by have := hm i hi; positivity)
  have hsum : (∑ i ∈ s, (1 + 1 / (3 * m i))) / s.card = 1 + (∑ i ∈ s, 1 / m i) / (3 * s.card) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have : ∑ i ∈ s, 1 / (3 * m i) = (∑ i ∈ s, 1 / m i) / 3 := by
      rw [sum_div]; refine sum_congr rfl (fun i hi => ?_)
      have := (hm i hi).ne'; field_simp
    rw [this]; field_simp
  rw [hsum] at hprod
  calc (2 : ℝ) ^ j ≤ 3 ^ s.card * ∏ i ∈ s, (1 + 1 / (3 * m i)) := h
    _ ≤ 3 ^ s.card * (1 + (∑ i ∈ s, 1 / m i) / (3 * s.card)) ^ s.card :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (3 + (∑ i ∈ s, 1 / m i) / s.card) ^ s.card := by
        rw [← mul_pow]; congr 1; field_simp

/-- **R–T Corollary 4.4 (core).** If moreover C = 3^q/2^j < 1, the harmonic mean h = q/S satisfies
    h ≤ 1/(2^{j/q} − 3). -/
theorem rt_cor44 (q j : ℕ) (hq : 0 < q) (S : ℝ) (hS : 0 < S)
    (hC : (3 : ℝ) ^ q < 2 ^ j) (h : (2 : ℝ) ^ j ≤ (3 + S / q) ^ q) :
    (q : ℝ) / S ≤ 1 / ((2 : ℝ) ^ ((j : ℝ) / q) - 3) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  -- q-th root of both inequalities
  have root : ∀ x : ℝ, 0 ≤ x → (x ^ q) ^ ((q : ℝ)⁻¹) = x := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_inv_cancel₀ hq'.ne', Real.rpow_one]
  have h2 : (2 : ℝ) ^ ((j : ℝ) / q) = ((2 : ℝ) ^ j) ^ ((q : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_eq_mul_inv]
  have hup : (2 : ℝ) ^ ((j : ℝ) / q) ≤ 3 + S / q := by
    rw [h2, ← root (3 + S / q) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h (by positivity)
  have hlow : 3 < (2 : ℝ) ^ ((j : ℝ) / q) := by
    rw [h2, ← root 3 (by norm_num)]
    exact Real.rpow_lt_rpow (by positivity) hC (by positivity)
  have hpos : 0 < (2 : ℝ) ^ ((j : ℝ) / q) - 3 := by linarith
  have : (2 : ℝ) ^ ((j : ℝ) / q) - 3 ≤ S / q := by linarith
  rw [div_le_div_iff₀ hS hpos]
  have := mul_le_mul_of_nonneg_left this hq'.le
  rw [mul_div_cancel₀ _ hq'.ne'] at this
  linarith

/-- **First crossing ⇒ convergent (Legendre).** If a code first crosses at odd step j ≥ 1 with A
    halvings (0 < A − jα), the threshold satisfies 2^{A−jα} ≤ 1 + j/(3n) (from the envelope and the
    trivial bound), and n > 2j²/(3 ln 2), then A/j is a convergent of log₂3. -/
theorem first_crossing_convergent (j A : ℕ) (hj : 0 < j) (n : ℝ) (hn : 0 < n)
    (hcross : 0 < (A : ℝ) - j * α)
    (hz : (2 : ℝ) ^ ((A : ℝ) - j * α) ≤ 1 + j / (3 * n))
    (hbig : 2 * (j : ℝ) ^ 2 < 3 * n * Real.log 2) :
    ∃ m, (Rat.divInt (A : ℤ) (j : ℤ)) = α.convergent m := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- D := A - jα ≤ log2(1 + j/(3n)) ≤ j/(3n ln 2) < 1/(2j)
  have hD : (A : ℝ) - j * α ≤ Real.logb 2 (1 + j / (3 * n)) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hz
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hlog : Real.logb 2 (1 + j / (3 * n)) ≤ (j / (3 * n)) / Real.log 2 := by
    rw [Real.logb]
    apply div_le_div_of_nonneg_right _ hl2.le
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (j : ℝ) / (3 * n) by positivity)
    linarith
  have hsmall : (A : ℝ) - j * α < 1 / (2 * j) := by
    have : (j : ℝ) / (3 * n) / Real.log 2 < 1 / (2 * j) := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  -- Legendre
  set q : ℚ := Rat.divInt (A : ℤ) (j : ℤ) with hqdef
  have hqreal : (q : ℝ) = A / j := by
    rw [hqdef, Rat.divInt_eq_div]; push_cast; ring
  have hden : (q.den : ℝ) ≤ j := by
    have hd := Rat.den_dvd (A : ℤ) (j : ℤ)
    have : (q.den : ℤ) ≤ j := Int.le_of_dvd (by exact_mod_cast hj) hd
    exact_mod_cast this
  have hdenpos : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  apply Real.exists_rat_eq_convergent
  rw [hqreal, abs_sub_comm, abs_of_pos (by rw [div_sub' hj'.ne']; exact div_pos (by linarith) hj')]
  calc (A : ℝ) / j - α = ((A : ℝ) - j * α) / j := by field_simp
    _ < 1 / (2 * j) / j := div_lt_div_of_pos_right hsmall hj'
    _ = 1 / (2 * (j : ℝ) ^ 2) := by field_simp
    _ ≤ 1 / (2 * (q.den : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith

end Collatz
