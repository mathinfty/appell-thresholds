import GridControl
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# A quantitative obstruction to a real-rooted tail for Appell polynomials

The inputs are a centered, unit-variance formal cumulant series and the
direct factorization of a finite collection of Appell polynomials into
linear factors with real roots. No estimates on those roots are assumed.
-/

variable {K : ℂ⟦X⟧} {n k : ℕ} {m R : ℝ}

/-- The Taylor section at z, now viewed as a polynomial in s. -/
def timeSection (K : ℂ⟦X⟧) (n : ℕ) (m z : ℂ) : ℂ[X] :=
  ∑ k ∈ range (n+1), timePoly K m k * C (z^k)

lemma timeSection_eval (h : Standard K) (n : ℕ) (m z s : ℂ) :
    (timeSection K n m z).eval s = (sectionAt K n (m*s)).eval z := by
  rw [timeSection, eval_finsetSum, section_eval]
  simp only [eval_mul, eval_C, timePoly_eval h]

lemma timeSection_degree (K : ℂ⟦X⟧) (n : ℕ) (m z : ℂ) :
    (timeSection K n m z).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_mul_C_le _ _).trans
    ((timePoly_degree K m i).trans (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma timeSection_linear (h : Standard K) (n : ℕ) (m z : ℂ) :
    (timeSection K n m z).coeff 1 = -m * (PowerSeries.trunc (n+1) K).eval z := by
  rw [timeSection, finsetSum_coeff, eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ n),
    Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [coeff_mul_C, timePoly_linear h, PowerSeries.coeff_trunc,
    ite_eq_left (mem_range.mp hk), mul_assoc]

lemma cumulant_bound (hn : 2 ≤ n) (h : Standard K) (hm : 0 < m)
    (hR : m*R^2 = n) (hr : 0 < R) (hg : GoodGrid K n m)
    {z : ℂ} (hz : ‖z‖ ≤ shrink * R) :
    ‖(PowerSeries.trunc (n+1) K).eval z‖ ≤ n / m := by
  have h0 : (timeSection K n m z).eval 0 = 1 := by
    rw [timeSection_eval h, mul_zero, sectionAt, symbol_zero, PowerSeries.trunc_one, eval_one]
  have hne : ∀ s : ℂ, ‖s‖ ≤ 1 → (timeSection K n m z).eval s ≠ 0 := by
    intro s hs
    rw [timeSection_eval h]
    exact section_nonzero hn h hm hR hr hg hs hz
  have hb := (linear_coefficient _ h0 hne).trans (Nat.cast_le.mpr (timeSection_degree _ _ _ _))
  rw [timeSection_linear h, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hm, mul_comm] at hb
  exact (le_div_iff₀ hm).mpr hb

/-- Finite grid bound, coefficient form. The radius in this inequality
is chosen by mR²=n. It is uniform over all orders up to n. -/
theorem finite_grid (hn : 2 ≤ n) (h : Standard K) (hm : 0 < m)
    (hR : m*R^2 = n) (hr : 0 < R) (hg : GoodGrid K n m) (hk : k ≤ n) :
    ‖PowerSeries.coeff k K‖ * (shrink * R)^k ≤ R^2 := by
  have hu := coefficient_on_circle _ (mul_pos shrink_pos hr)
    (fun _ hz => cumulant_bound hn h hm hR hr hg hz.le) k
  rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hk),
    le_div_iff₀ (pow_pos (mul_pos shrink_pos hr) _)] at hu
  rwa [← hR, mul_div_cancel_left₀ _ hm.ne'] at hu

/-- A usable linear constant for any nonzero coefficient of order at least three. -/
def slope (K : ℂ⟦X⟧) (k : ℕ) : ℝ :=
  (min 1 (‖PowerSeries.coeff k K‖ * shrink^k))^2

theorem slope_pos (hc : PowerSeries.coeff k K ≠ 0) : 0 < slope K k := by
  have hd := shrink_pos
  unfold slope
  positivity

private lemma scale_back (hn : 2 ≤ n) (h : Standard K) (hm : 0 < m)
    (hR : m*R^2 = n) (hr : 0 < R) (hg : GoodGrid K n m)
    (hk : 3 ≤ k) (hkn : k ≤ n) :
    slope K k * n ≤ m := by
  have hd := shrink_pos
  let b := min 1 (‖PowerSeries.coeff k K‖ * shrink^k)
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb : b * R ≤ 1 := by
    by_cases hsmall : R ≤ 1
    · exact (mul_le_of_le_one_left hr.le (min_le_left _ _)).trans hsmall
    have hlarge : 1 ≤ R := le_of_not_ge hsmall
    have hu := finite_grid hn h hm hR hr hg hkn
    rw [mul_pow, ← mul_assoc] at hu
    apply le_of_mul_le_mul_right _ (pow_pos hr 2)
    rw [one_mul, mul_assoc, ← pow_succ']
    exact le_trans (mul_le_mul (min_le_right _ _) (pow_le_pow_right₀ hlarge hk)
      (by positivity) (by positivity)) hu
  have h2 := pow_le_one₀ (mul_nonneg hb0 hr.le) hb (n := 2)
  change b^2 * n ≤ m
  rw [← hR]
  calc
    _ = m * (b*R)^2 := by ring
    _ ≤ m := mul_le_of_le_one_right hm.le h2

/-- Lower bound from just the n+1 indicated times. Each admissibility
hypothesis is a real-root factorization of the Appell polynomial. -/
theorem grid_lower (h : Standard K) (hk : 3 ≤ k) (hkn : k ≤ n)
    (hm : 0 < m) (hg : GoodGrid K n m) :
    slope K k * n ≤ m := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let R := Real.sqrt (n/m)
  have hr : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR : m*R^2 = n := by
    rw [show R = Real.sqrt (n/m) by rfl, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hm.ne']
  exact scale_back (by omega) h hm hR hr hg hk hkn

/-- The general linear obstruction for positive real parameters. -/
theorem real_tail_lower (h : Standard K) (hk : 3 ≤ k)
    (hc : PowerSeries.coeff k K ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, k ≤ n → ∀ m : ℝ, 0 < m →
      (∀ t : ℝ, m ≤ t → Admissible K n t) → c * n ≤ m := by
  refine ⟨slope K k, slope_pos hc, ?_⟩
  intro n hkn m hm htail
  refine grid_lower h hk hkn hm ?_
  intro i _
  apply htail
  exact le_mul_of_one_le_right hm.le (le_add_of_nonneg_right (by positivity))

#print axioms Appell.finite_grid
#print axioms Appell.real_tail_lower

end Appell
