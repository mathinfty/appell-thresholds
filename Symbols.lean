import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# Appell symbols and the time variable

A formal cumulant series K is centered and has unit variance. We use
exp(-t K) without the dilation of its variable. Positive dilation of
a root list has no effect on the property that all zeros are real.
-/

structure Standard (K : ℂ⟦X⟧) : Prop where
  zero : PowerSeries.constantCoeff K = 0
  one : PowerSeries.coeff 1 K = 0
  two : PowerSeries.coeff 2 K = 1 / 2

/-- The formal series exp(-t K). -/
def symbol (K : ℂ⟦X⟧) (t : ℂ) : ℂ⟦X⟧ :=
  (PowerSeries.rescale (-t) (PowerSeries.exp ℂ)).subst K

/-- The degree n Appell polynomial before the positive dilation by 1/√t. -/
def polynomial (K : ℂ⟦X⟧) (n : ℕ) (t : ℝ) : ℂ[X] :=
  ∑ k ∈ range (n+1), monomial (n-k)
    ((n.descFactorial k : ℂ) * PowerSeries.coeff k (symbol K t))

/-- All n roots are real, with multiplicities allowed. -/
def Admissible (K : ℂ⟦X⟧) (n : ℕ) (t : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, polynomial K n t = ∏ i, (X - C (x i : ℂ))

variable {K : ℂ⟦X⟧}

lemma symbol_zero (K : ℂ⟦X⟧) : symbol K 0 = 1 := by
  simp [symbol, PowerSeries.rescale_zero]
  simpa using (PowerSeries.subst_C (a := K) (1 : ℂ))

lemma symbol_cancel (h : Standard K) (t : ℂ) :
    symbol K t * symbol K (-t) = 1 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h.zero
  calc
    _ = symbol K 0 := by
      unfold symbol
      rw [← PowerSeries.subst_mul hs, PowerSeries.exp_mul_exp_eq_exp_add]
      simp
    _ = 1 := symbol_zero _

/-- The kth coefficient of exp(-msK) as a polynomial in s. -/
def timePoly (K : ℂ⟦X⟧) (m : ℂ) (k : ℕ) : ℂ[X] :=
  ∑ j ∈ range (k + 1), monomial j
    ((-m)^j * PowerSeries.coeff j (PowerSeries.exp ℂ) * PowerSeries.coeff k (K^j))

lemma timePoly_degree (K : ℂ⟦X⟧) (m : ℂ) (k : ℕ) :
    (timePoly K m k).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

lemma timePoly_eval (h : Standard K) (m s : ℂ) (k : ℕ) :
    (timePoly K m k).eval s = PowerSeries.coeff k (symbol K (m * s)) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h.zero
  rw [symbol, PowerSeries.coeff_subst' hs,
    finsum_eq_sum_of_support_subset _ (s := range (k+1)) ?_, timePoly, eval_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [eval_monomial, PowerSeries.coeff_rescale, ← neg_mul, mul_pow, smul_eq_mul]
    ring
  · intro j hj
    apply mem_range.mpr
    by_contra! hkj
    have hv := PowerSeries.X_pow_dvd_iff.mp
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr h.zero) j) k hkj
    apply hj
    simp [hv]

lemma timePoly_linear (h : Standard K) (m : ℂ) (k : ℕ) :
    (timePoly K m k).coeff 1 = -m * PowerSeries.coeff k K := by
  rcases k with _ | k
  · rw [timePoly, finsetSum_coeff]
    simp [coeff_monomial, h.zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [timePoly, finsetSum_coeff, sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [coeff_monomial, PowerSeries.coeff_exp]
  · intro j _ hj
    simp [coeff_monomial, Ne.symm hj]

lemma symbol_initial (h : Standard K) (t : ℂ) :
    PowerSeries.coeff 0 (symbol K t) = 1 ∧
    PowerSeries.coeff 1 (symbol K t) = 0 ∧
    PowerSeries.coeff 2 (symbol K t) = -t / 2 := by
  have hs : (PowerSeries.X : ℂ⟦X⟧)^2 ∣ K := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    interval_cases j
    · exact (PowerSeries.coeff_zero_eq_constantCoeff_apply K).trans h.zero
    · exact h.one
  have h2 : PowerSeries.coeff 2 (K^2) = 0 := by
    have hh := pow_dvd_pow_of_dvd hs 2
    rw [← pow_mul] at hh
    exact PowerSeries.X_pow_dvd_iff.mp hh 2 (by decide)
  have he (k : ℕ) : PowerSeries.coeff k (symbol K t) =
      (timePoly K t k).eval 1 := by simpa using (timePoly_eval h t 1 k).symm
  rw [he, he, he]
  simp [timePoly, Finset.sum_range_succ, h.one, h.two, h2, PowerSeries.coeff_exp]
  ring

end Appell
