import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

/-!
# Polynomial bounds away from the interpolation grid

We use the n+1 equally spaced points in [1,2]. Each basis polynomial
is bounded by 18^n on the unit disk.
-/

lemma exp_bound (n : ℕ) : Real.exp (n : ℝ) ≤ 3^n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

lemma factorial_bound (n : ℕ) :
    (n : ℝ)^n / n.factorial ≤ 3^n :=
  (Real.pow_div_factorial_le_exp _ (by positivity) n).trans (exp_bound n)

lemma width_bound (n : ℕ) : ((n+1 : ℕ) : ℝ) ≤ 2^n := by
  exact_mod_cast (show n + 1 ≤ 2^n from Nat.lt_two_pow_self)

def grid (n j : ℕ) : ℂ := 1 + (j : ℂ) / n

lemma grid_injective {n : ℕ} (hn : 0 < n) : Function.Injective (grid n) := by
  intro i j hij
  have e := add_left_cancel (show 1 + (i : ℂ) / n = 1 + (j : ℂ) / n from hij)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact_mod_cast (div_left_inj₀ hn').mp e

lemma grid_norm {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) : ‖grid n j‖ ≤ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (norm_add_le _ _).trans
  rw [norm_one, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have h : (j:ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hj)
  linarith

private def delta (j i : ℕ) : ℝ := if i = j then 1 else |(j:ℝ) - i|

private lemma prod_delta {n j : ℕ} (hj : j ≤ n) :
    ∏ i ∈ range (n+1), delta j i = (j.factorial : ℝ) * (n-j).factorial := by
  induction n, hj using Nat.le_induction with
  | base =>
    rw [prod_range_succ]
    simp only [delta, ite_true, mul_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      ← prod_range_reflect (fun i => ((i + 1 : ℕ) : ℝ)) j]
    refine prod_congr rfl fun i hi => ?_
    have hij := mem_range.mp hi
    rw [ite_eq_right hij.ne, show j - 1 - i + 1 = j-i by omega, Nat.cast_sub hij.le,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij.le))]
  | succ n hj ih =>
    rw [prod_range_succ, ih]
    have hnj : j ≤ n+1 := by omega
    have he : delta j (n+1) = ((n+1-j : ℕ) : ℝ) := by
      rw [delta, ite_eq_right (by omega), abs_sub_comm, Nat.cast_sub hnj,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnj))]
    rw [he, show n+1-j = n-j+1 by omega, Nat.factorial_succ]
    push_cast
    ring

private lemma grid_product {n j : ℕ} (hj : j ∈ range (n+1)) :
    ∏ i ∈ (range (n+1)).erase j, ‖grid n j - grid n i‖ =
    (j.factorial : ℝ) * (n-j).factorial / n^n := by
  have hd : (∏ i ∈ (range (n+1)).erase j, delta j i) =
      (j.factorial : ℝ) * (n-j).factorial := by
    have he := prod_erase_mul (range (n+1)) (delta j) hj
    rw [show delta j j = 1 by simp [delta], mul_one, prod_delta
      (Nat.le_of_lt_succ (mem_range.mp hj))] at he
    exact he
  rw [← hd]
  calc
    _ = ∏ i ∈ (range (n+1)).erase j, delta j i / (n : ℝ) := by
      refine prod_congr rfl fun i hi => ?_
      rw [grid, grid, add_sub_add_left_eq_sub, ← sub_div, norm_div, Complex.norm_natCast,
        delta, ite_eq_right (mem_erase.mp hi).1]
      have h : (j:ℂ) - i = (((j:ℝ) - i) : ℝ) := by push_cast; rfl
      rw [h, Complex.norm_real, Real.norm_eq_abs]
    _ = _ := by rw [prod_div_distrib, prod_const, card_erase_of_mem hj, card_range,
                    Nat.add_sub_cancel]

private lemma basis_bound {n j : ℕ} (hn : 0 < n) (hj : j ∈ range (n+1))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(Lagrange.basis (range (n+1)) (grid n) j).eval z‖ ≤ (18:ℝ)^n := by
  have hle : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hb : (∏ i ∈ (range (n+1)).erase j, ‖z-grid n i‖) ≤ (3:ℝ)^n := by
    have he : (∏ _i ∈ (range (n+1)).erase j, (3:ℝ)) = 3^n := by
      rw [prod_const, card_erase_of_mem hj, card_range, Nat.add_sub_cancel]
    rw [← he]
    refine Finset.prod_le_prod₀ (by intros; positivity) ?_
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)
    exact (norm_sub_le _ _).trans (by linarith [grid_norm hn hi'])
  have hjp : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hjq : 0 < ((n-j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n-j)
  have hnf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have he : ((n.choose j:ℝ) * j.factorial * (n-j).factorial) = (n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hc : (n.choose j:ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow n j
  rw [Lagrange.basis, eval_prod, norm_prod]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
    norm_mul, norm_inv, prod_mul_distrib, prod_inv_distrib, grid_product hj]
  calc
    _ ≤ (((j.factorial:ℝ) * (n-j).factorial / n^n)⁻¹) * (3:ℝ)^n :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((n:ℝ)^n / n.factorial) * n.choose j * 3^n := by
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      nlinarith
    _ ≤ (3:ℝ)^n * 2^n * 3^n := by
      gcongr
      exact factorial_bound n
    _ = 18^n := by rw [← mul_pow, ← mul_pow]; norm_num

lemma interpolate_bound {n : ℕ} (hn : 0 < n) {p : ℂ[X]} (hp : p.natDegree ≤ n)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ i ≤ n, ‖p.eval (grid n i)‖ ≤ A ^ n)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ (36 * A)^n := by
  have hd : p.degree < ↑(range (n+1)).card := by
    rw [card_range]
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hp) (by exact_mod_cast Nat.lt_succ_self n)
  rw [Lagrange.eq_interpolate (grid_injective hn).injOn hd, Lagrange.interpolate_apply,
    eval_finsetSum]
  calc
    _ ≤ ∑ _i ∈ range (n+1), A^n * 18^n := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [eval_mul, eval_C, norm_mul]
      exact mul_le_mul (h i (Nat.le_of_lt_succ (mem_range.mp hi))) (basis_bound hn hi hz)
        (norm_nonneg _) (by positivity)
    _ = ((n+1 : ℕ) : ℝ) * (A^n * 18^n) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2^n * (A^n * 18^n) := mul_le_mul_of_nonneg_right (width_bound n) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]; congr 1; ring

end Appell
