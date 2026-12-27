import AppellThreshold
import AppellUpper

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# Two-sided estimates with a universal finite-jet scale

The time parameter runs over all positive real numbers. The threshold
is the supremum of 0 and the positive times when a full factorization
with real roots fails. Membership at the supremum is not required.
-/

variable {K : ℂ⟦X⟧} {n k : ℕ} {m t R L : ℝ}

def jetScale (K : ℂ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) : ℝ :=
  (Ico 2 n).sup' ⟨2, mem_Ico.mpr ⟨le_rfl, hn⟩⟩
    (fun j => |drift K j| ^ (((j-1:ℕ) : ℝ)⁻¹))

def badTimes (K : ℂ⟦X⟧) (n : ℕ) : Set ℝ :=
  {t : ℝ | t = 0 ∨ 0 < t ∧ ¬ Admissible K n t}

def threshold (K : ℂ⟦X⟧) (n : ℕ) : ℝ := sSup (badTimes K n)

/-- A small explicit universal constant supplied by grid interpolation. -/
def lower : ℝ := (shrink^3 / 3)^2

theorem lower_pos : 0 < lower := by
  have := shrink_pos
  unfold lower
  positivity

lemma jetScale_nonneg (K : ℂ⟦X⟧) (hn : 3 ≤ n) : 0 ≤ jetScale K n hn := by
  unfold jetScale
  refine le_trans ?_ (le_sup' _ (mem_Ico.mpr ⟨le_rfl, (show 2 < n from hn)⟩))
  exact Real.rpow_nonneg (abs_nonneg _) _

lemma jetScale_controls (K : ℂ⟦X⟧) (hn : 3 ≤ n) :
    ScaleBound K n (jetScale K n hn) := by
  intro j hj hj'
  have he := Real.rpow_inv_natCast_pow (abs_nonneg (drift K j)) (by omega : j-1 ≠ 0)
  exact he.ge.trans (pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _)
    (le_sup' (fun i => |drift K i| ^ (((i-1:ℕ) : ℝ)⁻¹)) (mem_Ico.mpr ⟨hj,hj'⟩)) _)

lemma jetScale_minimal (hn : 3 ≤ n) (hL : 0 ≤ L) (hc : ScaleBound K n L) :
    jetScale K n hn ≤ L := by
  unfold jetScale
  apply Finset.sup'_le
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  have he := Real.pow_rpow_inv_natCast hL (by omega : j-1 ≠ 0)
  exact le_trans (Real.rpow_le_rpow (abs_nonneg _) (hc j hj hj') (by positivity)) he.le

lemma drift_abs (ha : RealDrift K) (j : ℕ) :
    |drift K j| = ‖PowerSeries.coeff (j+1) K‖ * ((j:ℝ)+1) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← ha j, PowerSeries.coeff_derivative,
    norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]

private lemma elementary (j : ℕ) (hj : 2 ≤ j) :
    (j:ℝ) + 1 ≤ (3:ℝ)^(j-1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [show j+1-1 = j-1+1 by omega, pow_succ, Nat.cast_succ]
    linarith

lemma scale_of_grid (h : Standard K) (ha : RealDrift K) (hn : 3 ≤ n)
    (hm : 0 < m) (hR : m * R^2 = n) (hr : 0 < R) (hg : GoodGrid K n m) :
    jetScale K n hn ≤ 3 / (shrink^3 * R) := by
  have hs := shrink_pos
  apply jetScale_minimal hn (by positivity)
  intro j hj hj'
  have hf := finite_grid (by omega) h hm hR hr hg (show j+1 ≤ n by omega)
  have hid : ‖PowerSeries.coeff (j+1) K‖ * (shrink^3 * R)^(j-1) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr 2)
    rw [one_mul, mul_assoc, mul_pow, mul_assoc, ← pow_add, ← pow_mul, show j-1+2 = j+1 by omega]
    rw [mul_pow] at hf
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.le
        (by norm_num [shrink]) (by omega : j+1 ≤ 3*(j-1))) (by positivity))
      (norm_nonneg _)) hf
  rw [drift_abs ha, div_pow, le_div_iff₀ (by positivity), mul_right_comm]
  exact (mul_le_of_le_one_left (by positivity) hid).trans (elementary j hj)

/-- Lower estimate for the maximum of *all* higher coefficients. -/
theorem grid_obstruction (h : Standard K) (ha : RealDrift K)
    (hn : 3 ≤ n) (hm : 0 < m) (hg : GoodGrid K n m) :
    lower * jetScale K n hn ^ 2 * n ≤ m := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let R := Real.sqrt (n/m)
  have hr : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR : m*R^2 = n := by
    rw [show R = Real.sqrt (n/m) by rfl, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hm.ne']
  have hs := shrink_pos
  have hL := scale_of_grid h ha hn hm hR hr hg
  calc
    _ ≤ lower * (3/(shrink^3*R))^2 * n := by
      have := lower_pos
      have := jetScale_nonneg K hn
      gcongr
    _ = m := by rw [← hR]; unfold lower; field_simp

/-- Works at equality, also when all higher coefficients vanish. -/
theorem upper_at_scale (h : Standard K) (ha : RealDrift K) (hn : 3 ≤ n)
    (ht : 0 < t) (hb : upper * jetScale K n hn ^ 2 * n ≤ t) :
    Good (polynomial K n t) ∧ Admissible K n t := by
  have hL := jetScale_nonneg K hn
  have hu := upper_pos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let M := Real.sqrt (t / (upper * n))
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have he : upper * M^2 * n = t := by
    dsimp [M]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hl : jetScale K n hn ≤ M := by
    rw [← he] at hb
    exact (pow_le_pow_iff_left₀ hL hM.le (by decide : 2 ≠ 0)).mp
      (le_of_mul_le_mul_left (le_of_mul_le_mul_right hb hn') hu)
  refine real_tail_upper h ha (by omega) hM ?_ he.le
  intro j hj hj'
  exact (jetScale_controls K hn j hj hj').trans (pow_le_pow_left₀ hL hl _)

/-- Two absolute constants for an arbitrary real cumulant series. -/
theorem universal_threshold (h : Standard K) (ha : RealDrift K) (hn : 3 ≤ n) :
    lower * jetScale K n hn ^ 2 * n ≤ threshold K n ∧
    threshold K n ≤ upper * jetScale K n hn ^ 2 * n := by
  have h0 : (0:ℝ) ∈ badTimes K n := Or.inl rfl
  have hub : upper * jetScale K n hn ^ 2 * n ∈ upperBounds (badTimes K n) := by
    intro t htt
    rcases htt with rfl|⟨ht,hb⟩
    · have := upper_pos
      positivity
    exact le_of_not_ge (fun he => hb (upper_at_scale h ha hn ht he).2)
  have hbb : BddAbove (badTimes K n) := ⟨_, hub⟩
  refine ⟨?_, csSup_le ⟨0, h0⟩ hub⟩
  by_contra! hlt
  obtain ⟨m,hm,hm'⟩ := exists_between hlt
  have hm0 : 0 < m := lt_of_le_of_lt (le_csSup hbb h0) hm
  apply hm'.not_ge
  refine grid_obstruction h ha hn hm0 ?_
  intro i _
  have hmi : m ≤ m * (1 + (i:ℝ) / (n:ℝ)) :=
    le_mul_of_one_le_right hm0.le (le_add_of_nonneg_right (by positivity))
  by_contra hbad
  exact (lt_of_lt_of_le hm hmi).not_ge
    (le_csSup hbb (Or.inr ⟨lt_of_lt_of_le hm0 hmi,hbad⟩))

#print axioms Appell.grid_obstruction
#print axioms Appell.upper_at_scale
#print axioms Appell.universal_threshold

/-- The fixed-series form. Geometric growth of the coefficients of K'
and one nonzero coefficient above order two give linear growth. -/
theorem linear_threshold (h : Standard K) (ha : RealDrift K) (hk : 3 ≤ k)
    (hc : PowerSeries.coeff k K ≠ 0) (hL : 0 < L)
    (hb : ∀ j : ℕ, 2 ≤ j → |drift K j| ≤ L^(j-1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, k ≤ n →
        c * n ≤ threshold K n ∧ threshold K n ≤ C * n := by
  have hu := upper_pos
  have hl := lower_pos
  have hp : 0 < jetScale K k hk := by
    have hj := jetScale_controls K hk (k-1) (by omega) (by omega)
    have hk' : 0 < |drift K (k-1)| := by
      rw [drift_abs ha, Nat.sub_add_cancel (show 1 ≤ k by omega)]
      exact mul_pos (norm_pos_iff.mpr hc) (by positivity)
    apply lt_of_le_of_ne (jetScale_nonneg K hk)
    intro h0
    rw [← h0, zero_pow (by omega : k-1-1 ≠ 0)] at hj
    exact hk'.not_ge hj
  refine ⟨lower * jetScale K k hk ^ 2, upper * L^2, by positivity, by positivity, ?_⟩
  intro n hkn
  have hn : 3 ≤ n := hk.trans hkn
  have hnn := jetScale_nonneg K hn
  have h1 : jetScale K k hk ≤ jetScale K n hn := by
    apply jetScale_minimal hk hnn
    intro j hj hj'
    exact jetScale_controls K hn j hj (by omega)
  have h2 : jetScale K n hn ≤ L :=
    jetScale_minimal hn hL.le (fun j hj _ => hb j hj)
  have h3 := universal_threshold h ha hn
  constructor
  · apply le_trans _ h3.1
    gcongr
  · apply le_trans h3.2
    gcongr

#print axioms Appell.linear_threshold

end Appell
