import RootBounds
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# Extrapolation of the Taylor truncation from a real grid
-/

def GoodGrid (K : ℂ⟦X⟧) (n : ℕ) (m : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ n → Admissible K n (m * (1 + j / (n:ℝ)))

def sectionAt (K : ℂ⟦X⟧) (n : ℕ) (t : ℂ) : ℂ[X] :=
  PowerSeries.trunc (n+1) (symbol K t)

variable {K : ℂ⟦X⟧} {n k : ℕ} {m R : ℝ}

lemma grid_coefficient (hn : 2 ≤ n) (h : Standard K) (hm : 0 < m)
    (hR : m*R^2 = n) (hr : 0 < R) (hg : GoodGrid K n m)
    (hk : k ≤ n) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖PowerSeries.coeff k (symbol K (m*s))‖ * R^k ≤ (36*27)^n := by
  let f : ℂ[X] := timePoly K m k * C ((R:ℂ)^k)
  have hd : f.natDegree ≤ n := by
    exact (natDegree_mul_C_le _ _).trans ((timePoly_degree K m k).trans hk)
  have he (w : ℂ) :
      ‖f.eval w‖ = ‖PowerSeries.coeff k (symbol K (m*w))‖ * R^k := by
    dsimp [f]
    rw [eval_mul, eval_C, timePoly_eval h, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  rw [← he]
  refine interpolate_bound (by omega) hd (A := 27) (by norm_num) ?_ hs
  intro i hi
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htm : m*(1+i/(n:ℝ)) ≤ 2*m := by
    have hu : (i:ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hi)
    nlinarith
  rw [he, show (m:ℂ)*grid n i = (↑(m*(1+i/(n:ℝ))) : ℂ) by simp [grid]]
  exact coefficient_bound hn h hk (by positivity) htm hR hr (hg i hi)

lemma section_eval (K : ℂ⟦X⟧) (n : ℕ) (t z : ℂ) :
    (sectionAt K n t).eval z =
      ∑ k ∈ range (n+1), PowerSeries.coeff k (symbol K t) * z^k := by
  rw [sectionAt, eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ n)]
  refine sum_congr rfl fun k hk => ?_
  rw [PowerSeries.coeff_trunc, ite_eq_left (mem_range.mp hk)]

lemma section_bound (hn : 2 ≤ n) (h : Standard K) (hm : 0 < m)
    (hR : m*R^2 = n) (hr : 0 < R) (hg : GoodGrid K n m)
    {s : ℂ} (hs : ‖s‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = R) :
    ‖(sectionAt K n (m*s)).eval z‖ ≤ 1944^n := by
  rw [section_eval]
  calc
    _ ≤ ∑ _k ∈ range (n+1), ((36:ℝ)*27)^n := by
      refine norm_sum_le_of_le _ fun k hk => ?_
      rw [norm_mul, norm_pow, hz]
      exact grid_coefficient hn h hm hR hr hg (Nat.le_of_lt_succ (mem_range.mp hk)) hs
    _ ≤ 2^n * ((36:ℝ)*27)^n := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (width_bound n) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

lemma section_cancel (h : Standard K) (n : ℕ) (t : ℂ) :
    X^(n+1) ∣ sectionAt K n t * sectionAt K n (-t) - 1 := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub, sub_eq_zero, ← Polynomial.coeff_coe, sectionAt, sectionAt,
    Polynomial.coe_mul, ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ hj,
    symbol_cancel h, PowerSeries.coeff_one]
  simp [Polynomial.coeff_one]

def shrink : ℝ := 1 / (2 * 1944^2)

lemma shrink_pos : 0 < shrink := by norm_num [shrink]

private lemma small_error (n : ℕ) :
    shrink^(n+1) * (1944^n * 1944^n + 1) < 1 := by
  have hp : (1:ℝ) ≤ 1944^n * 1944^n := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  calc
    _ ≤ shrink^(n+1) * (2 * (1944^n * 1944^n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg shrink_pos.le _)
    _ = 2 * shrink * (shrink * (1944 * 1944))^n := by
      rw [pow_succ, mul_pow, mul_pow]
      ring
    _ ≤ 2 * shrink * 1 := by
      gcongr
      · exact mul_nonneg (by norm_num) shrink_pos.le
      · exact pow_le_one₀ (by norm_num [shrink]) (by norm_num [shrink])
    _ < 1 := by norm_num [shrink]

lemma section_nonzero (hn : 2 ≤ n) (h : Standard K) (hm : 0 < m)
    (hR : m*R^2 = n) (hr : 0 < R) (hg : GoodGrid K n m)
    {s z : ℂ} (hs : ‖s‖ ≤ 1) (hz : ‖z‖ ≤ shrink * R) :
    (sectionAt K n (m*s)).eval z ≠ 0 := by
  obtain ⟨q,hq⟩ := section_cancel h n (m*s)
  have hq' (w : ℂ) :
      ‖w‖^(n+1) * ‖q.eval w‖ = ‖(sectionAt K n (m*s)).eval w *
        (sectionAt K n (m*(-s))).eval w - 1‖ := by
    rw [mul_neg, ← eval_mul, ← eval_one (x := w), ← eval_sub, hq, eval_mul,
      eval_pow, eval_X, norm_mul, norm_pow]
  have hb : ‖q.eval z‖ ≤ (1944^n * 1944^n + 1)/R^(n+1) := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := Metric.ball (0:ℂ) R) Metric.isBounded_ball q.differentiable.diffContOnCl
    · intro w hw
      rw [frontier_ball _ hr.ne', Metric.mem_sphere, dist_zero_right] at hw
      rw [le_div_iff₀ (by positivity), mul_comm, ← hw, hq']
      apply (norm_sub_le _ _).trans
      rw [norm_mul, norm_one]
      gcongr
      · exact section_bound hn h hm hR hr hg hs hw
      · exact section_bound hn h hm hR hr hg (by simpa using hs : ‖-s‖ ≤ 1) hw
    · rw [closure_ball _ hr.ne', Metric.mem_closedBall, dist_zero_right]
      exact hz.trans (mul_le_of_le_one_left hr.le (by norm_num [shrink]))
  have hlt : ‖z‖^(n+1) * ‖q.eval z‖ < 1 := by
    calc
      _ ≤ (shrink * R)^(n+1) * ((1944^n * 1944^n + 1)/R^(n+1)) := by
        have hpos := shrink_pos
        gcongr
      _ = shrink^(n+1) * (1944^n * 1944^n + 1) := by
        rw [mul_pow]
        field_simp
      _ < 1 := small_error n
  intro he
  rw [hq', he] at hlt
  simp at hlt

end Appell
