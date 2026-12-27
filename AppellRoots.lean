import Symbols
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# The reversed Appell polynomial and the variance identity
-/

variable {K : ℂ⟦X⟧} {n : ℕ} {t : ℝ}

def revAppell (K : ℂ⟦X⟧) (n : ℕ) (t : ℝ) : ℂ[X] :=
  ∑ k ∈ range (n+1), C ((n.descFactorial k : ℂ) *
    PowerSeries.coeff k (symbol K t)) * X^k

lemma revAppell_coeff {k : ℕ} (hk : k ≤ n) :
    (revAppell K n t).coeff k =
      (n.descFactorial k : ℂ) * PowerSeries.coeff k (symbol K t) := by
  rw [revAppell, finsetSum_coeff, sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro b _ hb
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hb)]

lemma revAppell_prod (h : Standard K) (x : Fin n → ℝ)
    (hx : polynomial K n t = ∏ i, (X - C (x i : ℂ))) :
    revAppell K n t = ∏ i, (1 - C (x i : ℂ) * X) := by
  apply Polynomial.funext
  intro z
  by_cases hz : z = 0
  · subst z
    rw [← coeff_zero_eq_eval_zero, revAppell_coeff (by omega), (symbol_initial h t).1]
    simp [eval_prod]
  calc
    _ = z^n * (polynomial K n t).eval z⁻¹ := by
      rw [polynomial, revAppell, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [eval_mul, eval_C, eval_pow, eval_X, eval_monomial,
        show z^n = z^k * z^(n-k) by rw [← pow_add, Nat.add_sub_of_le hkn], inv_pow]
      field_simp
    _ = _ := by
      rw [hx, eval_prod, eval_prod, show z^n = ∏ _ : Fin n, z by simp, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      simp only [eval_sub, eval_X, eval_C, eval_one, eval_mul]
      field_simp

private lemma prod_coeff {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    let p : ℂ[X] := ∏ i ∈ s, (1 - C (x i : ℂ) * X)
    p.coeff 0 = 1 ∧ p.coeff 1 = -∑ i ∈ s, (x i : ℂ) ∧
      2 * p.coeff 2 = (∑ i ∈ s, (x i : ℂ))^2 - ∑ i ∈ s, (x i : ℂ)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, coeff_one]
    norm_num
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul,
      coeff_X_mul_zero, coeff_X_mul, mul_zero, sub_zero]
    obtain ⟨a,b,c⟩ := ih
    refine ⟨a, ?_, ?_⟩
    · rw [a,b]; ring
    · rw [b, mul_sub, c]; ring

lemma roots_variance (hn : 2 ≤ n) (h : Standard K) (x : Fin n → ℝ)
    (hx : polynomial K n t = ∏ i, (X - C (x i : ℂ))) :
    ∑ i, (x i)^2 = (n : ℝ) * (n - 1 : ℝ) * t := by
  have hp := prod_coeff univ x
  rw [← revAppell_prod h x hx] at hp
  obtain ⟨-,h1,h2⟩ := hp
  obtain ⟨-,l1,l2⟩ := symbol_initial h (t:ℂ)
  rw [revAppell_coeff (by omega), l1, mul_zero, eq_comm, neg_eq_zero] at h1
  rw [revAppell_coeff (by omega), l2, h1, zero_pow (by decide), zero_sub] at h2
  have hn2 : (n.descFactorial 2:ℂ) = (n:ℂ)*(n-1:ℂ) := by
    rw [Nat.descFactorial, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hn2] at h2
  have e : (∑ i, (x i:ℂ)^2) = (n:ℂ)*((n:ℂ)-1)*t := by
    rw [← neg_inj, ← h2]; ring
  exact_mod_cast e

end Appell
