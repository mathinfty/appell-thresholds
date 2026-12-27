import Symbols
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# Generating functions and the Appell recurrence

The geometric bounds on the higher coefficients will only require
the *derivative* of the formal cumulant generating series.
-/

variable {K : ℂ⟦X⟧} {t : ℝ} {n : ℕ}

def eSeries (z : ℂ) : ℂ⟦X⟧ := PowerSeries.rescale z (PowerSeries.exp ℂ)

lemma eSeries_coeff (z : ℂ) (j : ℕ) :
    PowerSeries.coeff j (eSeries z) = z^j / (j.factorial : ℂ) := by
  rw [eSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

lemma eSeries_deriv (z : ℂ) :
    d⁄dX (eSeries z) = PowerSeries.C z * eSeries z := by
  ext j
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, eSeries_coeff, eSeries_coeff,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ']
  have h : (j:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

lemma symbol_deriv (h : Standard K) (z : ℂ) :
    d⁄dX (symbol K z) = PowerSeries.C (-z) * d⁄dX K * symbol K z := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h.zero
  change d⁄dX ((eSeries (-z)).subst K) =
    PowerSeries.C (-z) * d⁄dX K * (eSeries (-z)).subst K
  rw [PowerSeries.derivative_subst hs, eSeries_deriv,
    PowerSeries.subst_mul hs, PowerSeries.subst_C]
  change PowerSeries.C (-z) * (eSeries (-z)).subst K * d⁄dX K = _
  ring

lemma polynomial_eval (K : ℂ⟦X⟧) (n : ℕ) (t : ℝ) (z : ℂ) :
    (polynomial K n t).eval z = (n.factorial:ℂ) *
      PowerSeries.coeff n (symbol K t * eSeries z) := by
  rw [polynomial, eval_finsetSum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : ((n-i).factorial:ℂ) * n.descFactorial i = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hik
  have hne : ((n-i).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [eval_monomial, eSeries_coeff, ← he]
  field_simp

lemma polynomial_derivative (K : ℂ⟦X⟧) (n : ℕ) (t : ℝ) :
    derivative (polynomial K (n+1) t) = C ((n:ℂ)+1) * polynomial K n t := by
  rw [polynomial, sum_range_succ, map_add, map_sum, derivative_monomial, Nat.sub_self,
    Nat.cast_zero, mul_zero, map_zero, add_zero, polynomial, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc : (n+1).descFactorial i * (n+1-i) = (n+1) * n.descFactorial i := by
    rw [mul_comm]
    change (n+1).descFactorial (i+1) = _
    rw [Nat.succ_descFactorial_succ]
  rw [derivative_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    ← mul_assoc, ← C_mul, show n + 1 - i - 1 = n-i by omega]
  have e : ((n+1).descFactorial i:ℂ) * (↑(n+1-i:ℕ):ℂ) =
      ((n:ℂ)+1) * n.descFactorial i := by exact_mod_cast hc
  rw [mul_right_comm _ (PowerSeries.coeff _ _), e, mul_assoc]

lemma polynomial_zero (h : Standard K) (t : ℝ) : polynomial K 0 t = 1 := by
  rw [polynomial, sum_range_succ, sum_range_zero, zero_add, (symbol_initial h t).1]
  simp

lemma polynomial_monic (h : Standard K) (n : ℕ) (t : ℝ) :
    (polynomial K n t).Monic ∧ (polynomial K n t).natDegree = n := by
  have hd : (polynomial K n t).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (Nat.sub_le _ _)
  have hc : (polynomial K n t).coeff n = 1 := by
    rw [polynomial, finsetSum_coeff, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [← C_mul_X_pow_eq_monomial, coeff_C_mul_X_pow, (symbol_initial h t).1]
      simp
    · intro i hii hi
      have := mem_range.mp hii
      rw [← C_mul_X_pow_eq_monomial, coeff_C_mul_X_pow, ite_eq_right (by omega)]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hd hc,
    le_antisymm hd (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))⟩

lemma eval_raising (h : Standard K) (n : ℕ) (t : ℝ) (z : ℂ) :
    (polynomial K (n+1) t).eval z =
    z * (polynomial K n t).eval z - (t:ℂ) *
      ∑ j ∈ range (n+1), PowerSeries.coeff j (d⁄dX K) * n.descFactorial j *
        (polynomial K (n-j) t).eval z := by
  let F := symbol K (t:ℂ) * eSeries z
  have hder : d⁄dX F = PowerSeries.C z * F - PowerSeries.C (t:ℂ) * (d⁄dX K * F) := by
    dsimp only [F]
    rw [Derivation.leibniz, symbol_deriv h, eSeries_deriv, map_neg,
      smul_eq_mul, smul_eq_mul]
    ring
  have he : (∑ j ∈ range (n+1), PowerSeries.coeff j (d⁄dX K) * n.descFactorial j *
      (polynomial K (n-j) t).eval z) =
      (n.factorial:ℂ) * PowerSeries.coeff n (d⁄dX K * F) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have he : ((n-j).factorial:ℂ) * n.descFactorial j = n.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [polynomial_eval, ← he]
    dsimp only [F]
    ring
  have hi := PowerSeries.coeff_derivative F n
  rw [hder, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hi
  rw [he, polynomial_eval, polynomial_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  change ((n:ℂ)+1) * _ * PowerSeries.coeff (n+1) F = z * (_ * PowerSeries.coeff n F) - _
  linear_combination -(n.factorial:ℂ) * hi

/-- The real numbers a_{j+1} bounding the terms in K'. -/
def drift (K : ℂ⟦X⟧) (j : ℕ) : ℝ := (PowerSeries.coeff j (d⁄dX K)).re

def RealDrift (K : ℂ⟦X⟧) : Prop :=
  ∀ j, PowerSeries.coeff j (d⁄dX K) = (drift K j:ℂ)

lemma drift_zero (h : Standard K) : drift K 0 = 0 := by
  simp [drift, PowerSeries.coeff_derivative, h.one]

lemma drift_one (h : Standard K) : drift K 1 = 1 := by
  rw [drift, PowerSeries.coeff_derivative, h.two]
  norm_num

def value (K : ℂ⟦X⟧) (n : ℕ) (t x : ℝ) : ℝ := ((polynomial K n t).eval (x:ℂ)).re

lemma value_zero (h : Standard K) (t x : ℝ) : value K 0 t x = 1 := by
  simp [value, polynomial_zero h]

lemma eval_real (h : Standard K) (ha : RealDrift K) (n : ℕ) (t x : ℝ) :
    (polynomial K n t).eval (x:ℂ) = (value K n t x:ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [polynomial_zero h, value_zero h]
    | succ n =>
      let a := x * value K n t x - t *
        ∑ j ∈ range (n+1), drift K j * n.descFactorial j * value K (n-j) t x
      have he : (polynomial K (n+1) t).eval (x:ℂ) = (a:ℂ) := by
        rw [eval_raising h, ih n (by omega)]
        dsimp only [a]
        push_cast
        congr 2
        refine sum_congr rfl fun j _ => ?_
        rw [ha j, ih (n-j) (by omega)]
      rw [value, he, Complex.ofReal_re]

lemma value_raising (h : Standard K) (ha : RealDrift K) (n : ℕ) (t x : ℝ) :
    value K (n+1) t x = x * value K n t x - t *
      ∑ j ∈ range (n+1), drift K j * n.descFactorial j * value K (n-j) t x := by
  apply Complex.ofReal_injective
  rw [← eval_real h ha, eval_raising h]
  unfold RealDrift at ha
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_natCast, eval_real h ha, ha]

end Appell
