import Interlacing

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# An optimized bound on the last bad time

The scale L need only control the coefficients of K' through degree n-1.
The result applies to formal power series, including any finite jet.
-/

variable {K : ℂ⟦X⟧} {t a q L : ℝ} {n : ℕ}

def ScaleBound (K : ℂ⟦X⟧) (n : ℕ) (L : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j < n → |drift K j| ≤ L^(j-1)

theorem parameter_bound (h : Standard K) (ha : RealDrift K) (ht : 0 < t)
    (hp : 0 < a) (hq : 0 ≤ q) (hq' : q < 1)
    (hn : 1 ≤ n) (hb : n * a^2 / t + 1 / (1-q)^2 ≤ 2)
    (hc : ScaleBound K n (a*q)) :
    Good (polynomial K n t) := by
  induction n, hn using Nat.le_induction with
  | base => exact good_one h t
  | succ k hk ih =>
    rw [Nat.cast_succ] at hb
    have hb' : (k:ℝ) * a^2 / t + 1 / (1-q)^2 ≤ 2 := by
      apply le_trans _ hb
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    have hc' : ScaleBound K k (a*q) := fun j hj hj' => hc j hj (by omega)
    exact good_succ h ha ht hp hk hq hq' hb (fun j hj hj' => hc j hj (by omega))
      (ih hb' hc')

def rootTwo : ℝ := (2:ℝ)^(1/(3:ℝ))

lemma rootTwo_gt : 1 < rootTwo :=
  Real.one_lt_rpow (by norm_num) (by norm_num)

lemma rootTwo_cube : rootTwo^3 = 2 := by
  unfold rootTwo
  rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]
  norm_num

/-- The constant 1/(2^(1/3)-1)^3, using the positive cube root. -/
def upper : ℝ := 1 / (rootTwo - 1)^3

theorem upper_pos : 0 < upper :=
  div_pos one_pos (pow_pos (sub_pos.mpr rootTwo_gt) _)

lemma optimization {r : ℝ} (hr : 1 < r) (hr3 : r^3 = 2)
    (ht : 0 < t) (hc : (1 / (r-1)^3 * L^2) * n ≤ t) :
    (n:ℝ) * (L*r/(r-1))^2 / t + 1 / (1-(r-1)/r)^2 ≤ 2 := by
  have hr0 := sub_pos.mpr hr
  have hr1 : 0 < r := lt_trans zero_lt_one hr
  have hid : 1 - (r-1)/r = 1/r := by field_simp; ring
  rw [hid, div_pow (1:ℝ) r, one_pow, one_div_one_div, ← hr3]
  rw [← le_sub_iff_add_le, div_le_iff₀ ht]
  calc
    _ = (r^3 - r^2) * ((1 / (r-1)^3 * L^2) * n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by nlinarith [mul_pos hr0 (sq_pos_of_pos hr1)])

theorem real_tail_upper (h : Standard K) (ha : RealDrift K) (hn : 1 ≤ n)
    (hL : 0 < L) (hc : ScaleBound K n L) (ht : upper * L^2 * n ≤ t) :
    Good (polynomial K n t) ∧ Admissible K n t := by
  have ht' : 0 < t := lt_of_lt_of_le (by have := upper_pos; positivity) ht
  have hr := rootTwo_gt
  have hr0 : 0 < rootTwo := by linarith
  have hr1 := sub_pos.mpr hr
  have he : L * rootTwo / (rootTwo-1) * ((rootTwo-1)/rootTwo) = L := by field_simp
  have hg : Good (polynomial K n t) := by
    refine parameter_bound h ha ht' (by positivity) (by positivity) ?_ hn
      (optimization hr rootTwo_cube ht' ht) ?_
    · exact (div_lt_one hr0).mpr (by linarith)
    · rw [he]
      exact hc
  exact ⟨hg, hg.admissible h⟩

#print axioms Appell.real_tail_upper

end Appell
