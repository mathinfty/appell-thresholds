import Coefficients
import Symbols
import AppellRoots
import Grid

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# Bounds from real roots

At time t in [m,2m] we test the reversed polynomial at radius R/n
where mR²=n. The first two coefficients suffice for the norm bound.
-/

variable {K : ℂ⟦X⟧} {n k : ℕ} {m R t : ℝ}

private lemma factor_loss (hk : k ≤ n) :
    (n:ℝ)^k / (n.descFactorial k:ℝ) ≤ 3^n := by
  have h1 : 0 < (n.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hk
  have h2 : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h3 : ((n-k).factorial:ℝ) * n.descFactorial k = (n.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have h4 : ((n-k).factorial:ℝ) ≤ (n:ℝ)^(n-k) := by
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le n k) _)
  apply le_trans _ (factorial_bound n)
  rw [div_le_div_iff₀ h1 h2, ← h3, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h1.le
  calc
    _ ≤ (n:ℝ)^k * (n:ℝ)^(n-k) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk]

private lemma root_sum_bound (hn : 2 ≤ n) (h : Standard K)
    (ht : 0 < t) (htm : t ≤ 2*m) (hR : m*R^2 = n)
    (x : Fin n → ℝ) (hx : polynomial K n t = ∏ i, (X - C (x i : ℂ))) :
    ∑ i, |x i| * (R / n) ≤ (n:ℝ) + n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : (∑ i, (x i)^2 * (R/n)^2) ≤ (n:ℝ) + n := by
    rw [← Finset.sum_mul, roots_variance hn h x hx]
    calc
      _ ≤ ((n:ℝ) * n * (2*m)) * (R/n)^2 := by gcongr; linarith
      _ = _ := by
        field_simp
        linarith
  have hf (i : Fin n) : |x i| * (R / n) ≤ ((x i)^2 * (R/n)^2 + 1) / 2 := by
    have hh := sq_nonneg (|x i| * (R/n)-1)
    rw [sub_sq, mul_pow, sq_abs] at hh
    linarith
  apply le_trans (sum_le_sum (fun i _ => hf i))
  rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

lemma reverse_bound (hn : 2 ≤ n) (h : Standard K)
    (ht : 0 < t) (htm : t ≤ 2*m) (hR : m*R^2 = n) (hr : 0 < R)
    (ha : Admissible K n t) (z : ℂ) (hz : ‖z‖ = R/n) :
    ‖(revAppell K n t).eval z‖ ≤ 9^n := by
  obtain ⟨x,hx⟩ := ha
  rw [revAppell_prod h x hx, eval_prod, norm_prod]
  calc
    _ ≤ ∏ i, (1 + |x i| * (R / n)) := by
      refine Finset.prod_le_prod₀ (by intros; positivity) ?_
      intro i _
      rw [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      apply (norm_sub_le _ _).trans
      rw [norm_one, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ Real.exp (∑ i, |x i| * (R / n)) :=
      Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)
    _ ≤ Real.exp ((n:ℝ) + n) := Real.exp_monotone (root_sum_bound hn h ht htm hR x hx)
    _ ≤ 9^n := by
      rw [Real.exp_add, show (9:ℝ) = 3 * 3 by norm_num, mul_pow]
      exact mul_le_mul (exp_bound n) (exp_bound n) (Real.exp_pos _).le (by positivity)

lemma coefficient_bound (hn : 2 ≤ n) (h : Standard K) (hk : k ≤ n)
    (ht : 0 < t) (htm : t ≤ 2*m) (hR : m*R^2 = n) (hr : 0 < R)
    (ha : Admissible K n t) :
    ‖PowerSeries.coeff k (symbol K t)‖ * R^k ≤ 27^n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hf : 0 < (n.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hk
  have hu := coefficient_on_circle _ (show 0 < R/n by positivity)
    (reverse_bound hn h ht htm hR hr ha) k
  rw [revAppell_coeff hk, norm_mul, Complex.norm_natCast] at hu
  calc
    _ ≤ (9:ℝ)^n * ((n:ℝ)^k / (n.descFactorial k:ℝ)) := by
      rw [div_pow] at hu
      field_simp at hu ⊢
      linarith
    _ ≤ 9^n * 3^n := mul_le_mul_of_nonneg_left (factor_loss hk) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

end Appell
