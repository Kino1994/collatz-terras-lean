/-
  The Rozier–Terracol remainder E_j(n) and its properties:
    · `iterate_T_add`  T^j(n + 2^j t) = T^j(n) + 3^q t        (Terras, exact affine form)
    · `E_succ`         E_{j+1} = E_j/2 (even step) or (3E_j+1)/2 (odd step)
    · `rt_lemma25`     Σ_{n<2^j} E_j(n) = j·2^j/4                (R–T Lemma 2.5: mean j/4)
    · `rt_thm24`       (3^q−2^q)/2^j ≤ E_j(n) ≤ (3^q−2^q)/2^q    (R–T Theorem 2.4)
    · `rt_lemmaA1`     parity vector 1^q 0^{j−q} with 3^q < 2^j ⇒ T^j(n) ≤ n (R–T Lemma A.1, d ≥ 1)
-/
module

public import CollatzTerras.Basic

@[expose] public section

namespace Collatz

open Finset

/-! ### Terras, exact affine form -/

lemma oddCount_succ' (j n : ℕ) :
    oddCount (j + 1) n = oddCount j (T n) + if n % 2 = 0 then 0 else 1 := by
  induction j with
  | zero => simp only [oddCount, Function.iterate_zero, id_eq, zero_add]; congr
  | succ j ih =>
    rw [oddCount, ih, oddCount, Function.iterate_succ_apply]
    ring

lemma oddCount_le (j n : ℕ) : oddCount j n ≤ j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih => simp only [oddCount]; split_ifs <;> omega

lemma T_add (n j t : ℕ) :
    T (n + 2 ^ (j + 1) * t) = T n + 2 ^ j * (if n % 2 = 0 then t else 3 * t) := by
  have h : 2 ^ (j + 1) * t = 2 * (2 ^ j * t) := by ring
  rw [h]
  set X := 2 ^ j * t
  unfold T
  split_ifs with h1 h2 h2 <;> try omega
  have : 2 ^ j * (3 * t) = 3 * X := by simp only [X]; ring
  omega

/-- **Terras, exact affine form.** T^j(n + 2^j t) = T^j(n) + 3^q t, and q does not change. -/
theorem iterate_T_add (j : ℕ) : ∀ n t : ℕ,
    T^[j] (n + 2 ^ j * t) = T^[j] n + 3 ^ (oddCount j n) * t ∧
      oddCount j (n + 2 ^ j * t) = oddCount j n := by
  induction j with
  | zero => intro n t; simp [oddCount]
  | succ j ih =>
    intro n t
    have hpar : (n + 2 ^ (j + 1) * t) % 2 = n % 2 := by
      have : 2 ^ (j + 1) * t = 2 * (2 ^ j * t) := by ring
      omega
    obtain ⟨h1, h2⟩ := ih (T n) (if n % 2 = 0 then t else 3 * t)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_add, h1,
      oddCount_succ', oddCount_succ', T_add, h2, hpar]
    refine ⟨?_, rfl⟩
    split_ifs <;> ring

/-! ### The remainder E_j(n) -/

/-- Rozier–Terracol remainder: T^j(n) = (3^q/2^j)·n + E_j(n). -/
noncomputable def E (j n : ℕ) : ℝ := (T^[j] n : ℝ) - (3 : ℝ) ^ (oddCount j n) / 2 ^ j * n

lemma E_succ (j n : ℕ) :
    E (j + 1) n = if (T^[j] n) % 2 = 0 then E j n / 2 else (3 * E j n + 1) / 2 := by
  have h2 := two_mul_T (T^[j] n)
  unfold E
  rw [Function.iterate_succ_apply']
  simp only [oddCount]
  split_ifs at h2 ⊢ with h
  · have : (2 : ℝ) * T (T^[j] n) = T^[j] n := by exact_mod_cast h2
    have hT : (T (T^[j] n) : ℝ) = T^[j] n / 2 := by linarith
    rw [hT, add_zero, pow_succ]; ring
  · have : (2 : ℝ) * T (T^[j] n) = 3 * T^[j] n + 1 := by exact_mod_cast h2
    have hT : (T (T^[j] n) : ℝ) = (3 * T^[j] n + 1) / 2 := by linarith
    rw [hT, pow_succ, pow_succ]; ring

lemma E_periodic (j n : ℕ) : E j (n + 2 ^ j) = E j n := by
  obtain ⟨h1, h2⟩ := iterate_T_add j n 1
  rw [mul_one] at h1 h2
  unfold E
  rw [h1, h2]
  push_cast
  field_simp
  ring

lemma parity_flip (j n : ℕ) : (T^[j] (n + 2 ^ j)) % 2 = 0 ↔ ¬ (T^[j] n) % 2 = 0 := by
  obtain ⟨h1, -⟩ := iterate_T_add j n 1
  rw [mul_one] at h1
  rw [h1]
  have : Odd (3 ^ oddCount j n) := Odd.pow (by decide)
  obtain ⟨r, hr⟩ := this
  omega

/-- **R–T Lemma 2.5.** Σ_{n < 2^j} E_j(n) = j·2^j/4: the mean remainder over a period is j/4. -/
theorem rt_lemma25 (j : ℕ) : ∑ n ∈ range (2 ^ j), E j n = j * 2 ^ j / 4 := by
  induction j with
  | zero => simp [E]
  | succ j ih =>
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    have : ∀ n ∈ range (2 ^ j), E (j + 1) n + E (j + 1) (2 ^ j + n) = 2 * E j n + 1 / 2 := by
      intro n _
      rw [add_comm (2 ^ j) n, E_succ, E_succ, E_periodic]
      by_cases h : (T^[j] n) % 2 = 0
      · have h' : ¬ (T^[j] (n + 2 ^ j)) % 2 = 0 := by rw [parity_flip]; simpa using h
        rw [ite_eq_left h, ite_eq_right h']; ring
      · have h' : (T^[j] (n + 2 ^ j)) % 2 = 0 := (parity_flip j n).mpr h
        rw [ite_eq_right h, ite_eq_left h']; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

/-- **R–T Theorem 2.4.** (3^q − 2^q)/2^j ≤ E_j(n) ≤ (3^q − 2^q)/2^q, where q = oddCount j n. -/
theorem rt_thm24 (j n : ℕ) :
    ((3 : ℝ) ^ (oddCount j n) - 2 ^ (oddCount j n)) / 2 ^ j ≤ E j n ∧
      E j n ≤ ((3 : ℝ) ^ (oddCount j n) - 2 ^ (oddCount j n)) / 2 ^ (oddCount j n) := by
  induction j with
  | zero => simp [E, oddCount]
  | succ j ih =>
    obtain ⟨hlo, hhi⟩ := ih
    have hqj := oddCount_le j n
    set q := oddCount j n with hq
    have h2q : (0 : ℝ) < 2 ^ q := by positivity
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hU : (0 : ℝ) ≤ (3 ^ q - 2 ^ q) / 2 ^ q :=
      div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) q)) h2q.le
    have hjq : (2 : ℝ) ^ q ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hqj
    rw [E_succ]
    simp only [oddCount, ← hq]
    split_ifs with h
    · simp only [add_zero]
      constructor
      · rw [pow_succ, ← div_div]; linarith
      · linarith
    · constructor
      · -- (3E+1)/2 ≥ (3^{q+1} − 2^{q+1})/2^{j+1}
        have key : ((3 : ℝ) ^ (q + 1) - 2 ^ (q + 1)) / 2 ^ (j + 1) =
            (3 * ((3 ^ q - 2 ^ q) / 2 ^ j) + 1) / 2 - (2 ^ j - 2 ^ q) / 2 ^ (j + 1) := by
          simp only [pow_succ]; field_simp; ring
        have hnn : (0 : ℝ) ≤ (2 ^ j - 2 ^ q) / 2 ^ (j + 1) :=
          div_nonneg (by linarith) (by positivity)
        rw [key]; linarith
      · have key : ((3 : ℝ) ^ (q + 1) - 2 ^ (q + 1)) / 2 ^ (q + 1) =
            (3 * ((3 ^ q - 2 ^ q) / 2 ^ q) + 1) / 2 := by
          simp only [pow_succ]; field_simp; ring
        rw [key]; linarith

/-! ### Lemma A.1: the parity vector 1^q 0^{j−q} -/

lemma E_all_odd (q n : ℕ) (h : ∀ i < q, (T^[i] n) % 2 ≠ 0) :
    oddCount q n = q ∧ E q n = ((3 : ℝ) ^ q - 2 ^ q) / 2 ^ q := by
  induction q with
  | zero => simp [E, oddCount]
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have hq := h q (by omega)
    refine ⟨by simp [oddCount, h1, hq], ?_⟩
    rw [E_succ, ite_eq_right hq, h2]
    simp only [pow_succ]; field_simp; ring

lemma E_after_evens (q s n : ℕ) (h : ∀ i, q ≤ i → i < q + s → (T^[i] n) % 2 = 0) :
    oddCount (q + s) n = oddCount q n ∧ E (q + s) n = E q n / 2 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi1 hi2 => h i hi1 (by omega))
    have he := h (q + s) (by omega) (by omega)
    rw [← add_assoc]
    refine ⟨by simp [oddCount, h1, he], ?_⟩
    rw [E_succ, ite_eq_left he, h2, pow_succ]; field_simp

/-- **R–T Lemma A.1 (case d ≥ 1, elementary).** If the parity vector of length j is 1^q 0^{j−q}
    and the coefficient is < 1 (3^q < 2^j), then T^j(n) ≤ n: there is no acyclic paradoxical
    sequence of this shape. (The case T^j(n) = n, a circuit, needs transcendental number theory.) -/
theorem rt_lemmaA1 (q j n : ℕ) (hqj : q ≤ j)
    (hodd : ∀ i < q, (T^[i] n) % 2 ≠ 0) (heven : ∀ i, q ≤ i → i < j → (T^[i] n) % 2 = 0)
    (hC : (3 : ℝ) ^ q < 2 ^ j) : T^[j] n ≤ n := by
  obtain ⟨s, rfl⟩ : ∃ s, j = q + s := ⟨j - q, by omega⟩
  obtain ⟨o1, e1⟩ := E_all_odd q n hodd
  obtain ⟨o2, e2⟩ := E_after_evens q s n heven
  have hE : E (q + s) n = ((3 : ℝ) ^ q - 2 ^ q) / 2 ^ (q + s) := by
    rw [e2, e1, pow_add]; field_simp
  have hT : (T^[q + s] n : ℝ) = (3 : ℝ) ^ q / 2 ^ (q + s) * n + ((3 : ℝ) ^ q - 2 ^ q) / 2 ^ (q + s) := by
    have := hE; unfold E at this; rw [o2, o1] at this; linarith
  by_contra hc
  push Not at hc
  have hc' : (n : ℝ) + 1 ≤ T^[q + s] n := by exact_mod_cast hc
  rw [hT] at hc'
  have h2 : (0 : ℝ) < 2 ^ (q + s) := by positivity
  have hn : (0 : ℝ) ≤ n := by positivity
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  -- 2^j (n+1) ≤ 3^q n + 3^q − 2^q  ⇒  (2^j − 3^q)(n+1) ≤ −2^q < 0, contradicting 3^q < 2^j
  have : (2 : ℝ) ^ (q + s) * (n + 1) ≤ 3 ^ q * n + (3 ^ q - 2 ^ q) := by
    have := mul_le_mul_of_nonneg_left hc' h2.le
    field_simp at this
    linarith
  nlinarith

end Collatz
