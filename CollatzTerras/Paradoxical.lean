/-
  Dynamical part of Rozier–Terracol, Theorem 4.2: for T(n) = n/2 | (3n+1)/2,
     T^j(n) / n = (3^q / 2^j) · ∏_{k<j, T^k n odd} (1 + 1/(3 T^k n)),
  hence if T^j(n) ≥ n then 2^j ≤ 3^q ∏ (1 + 1/(3 m_i)).
  Combined with `rt_cor43` and `rt_cor44` this gives Corollaries 4.3–4.4 for actual orbits.
-/
module

public import CollatzTerras.RozierTerracol

@[expose] public section

namespace Collatz

open Finset

lemma T_pos (m : ℕ) (hm : 0 < m) : 0 < T m := by
  unfold T; split <;> omega

lemma iterate_T_pos (k n : ℕ) (hn : 0 < n) : 0 < T^[k] n := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos _ ih

/-- Factor of one step: T(m) = m · f(m). -/
noncomputable def f (m : ℕ) : ℝ := if m % 2 = 0 then 1 / 2 else 3 / 2 * (1 + 1 / (3 * m))

lemma T_eq_mul_f (m : ℕ) (hm : 0 < m) : (T m : ℝ) = m * f m := by
  have h2 := two_mul_T m
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold f
  split_ifs at h2 ⊢ with h
  · have : (2 : ℝ) * T m = m := by exact_mod_cast h2
    linarith
  · have : (2 : ℝ) * T m = 3 * m + 1 := by exact_mod_cast h2
    field_simp
    linarith

lemma iterate_T_eq_prod (j n : ℕ) (hn : 0 < n) :
    (T^[j] n : ℝ) = n * ∏ k ∈ range j, f (T^[k] n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', T_eq_mul_f _ (iterate_T_pos j n hn), ih, prod_range_succ]
    ring

/-- The 3^q/2^j part of the product. -/
lemma prod_sign (j n : ℕ) :
    ∏ k ∈ range j, (if (T^[k] n) % 2 = 0 then (1 / 2 : ℝ) else 3 / 2) =
      (3 : ℝ) ^ (oddCount j n) / 2 ^ j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [prod_range_succ, ih]
    simp only [oddCount]
    split_ifs <;> (simp only [add_zero, pow_succ]; field_simp)

lemma card_filter_odd (j n : ℕ) :
    ((range j).filter (fun k => (T^[k] n) % 2 ≠ 0)).card = oddCount j n := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [range_add_one, filter_insert]
    simp only [oddCount]
    by_cases h : T^[j] n % 2 = 0
    · have h' : ¬ (T^[j] n % 2 ≠ 0) := by simpa using h
      rw [ite_eq_right h', ite_eq_left h, ih, add_zero]
    · have h' : T^[j] n % 2 ≠ 0 := h
      rw [ite_eq_left h', ite_eq_right h, card_insert_of_notMem (by simp), ih]

/-- **R–T Theorem 4.2, dynamical part.** If T^j(n) ≥ n, then
    2^j ≤ 3^q · ∏_{k<j odd} (1 + 1/(3 T^k n)), where q is the number of odd steps. -/
theorem rt_dynamic_inequality (j n : ℕ) (hn : 0 < n) (hpar : n ≤ T^[j] n) :
    (2 : ℝ) ^ j ≤ 3 ^ (oddCount j n) *
      ∏ k ∈ (range j).filter (fun k => (T^[k] n) % 2 ≠ 0), (1 + 1 / (3 * (T^[k] n : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : ∏ k ∈ range j, f (T^[k] n) =
      (3 : ℝ) ^ (oddCount j n) / 2 ^ j *
        ∏ k ∈ (range j).filter (fun k => (T^[k] n) % 2 ≠ 0), (1 + 1 / (3 * (T^[k] n : ℝ))) := by
    rw [prod_filter, ← prod_sign, ← prod_mul_distrib]
    refine prod_congr rfl (fun k _ => ?_)
    unfold f; split_ifs <;> simp_all
  have h1 : (1 : ℝ) ≤ ∏ k ∈ range j, f (T^[k] n) := by
    have := iterate_T_eq_prod j n hn
    have hle : (n : ℝ) ≤ T^[j] n := by exact_mod_cast hpar
    rw [this] at hle
    by_contra hc
    push Not at hc
    nlinarith
  rw [hprod] at h1
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h2j, one_mul] at h1
  exact h1

/-- **R–T Corollary 4.3 for orbits.** If T^j(n) ≥ n and there is at least one odd step, with S the
    sum of the reciprocals of the odd terms, then 2^j ≤ (3 + S/q)^q. -/
theorem rt_cor43_orbit (j n : ℕ) (hn : 0 < n) (hpar : n ≤ T^[j] n) (hq : 0 < oddCount j n) :
    (2 : ℝ) ^ j ≤ (3 + (∑ k ∈ (range j).filter (fun k => (T^[k] n) % 2 ≠ 0),
        1 / (T^[k] n : ℝ)) / oddCount j n) ^ oddCount j n := by
  set s := (range j).filter (fun k => (T^[k] n) % 2 ≠ 0)
  have hcard : s.card = oddCount j n := card_filter_odd j n
  have hs : s.Nonempty := by rw [← card_pos, hcard]; exact hq
  have h := rt_dynamic_inequality j n hn hpar
  rw [← hcard] at h ⊢
  exact rt_cor43 s hs (fun k => (T^[k] n : ℝ))
    (fun k _ => by exact_mod_cast iterate_T_pos k n hn) j h

end Collatz
