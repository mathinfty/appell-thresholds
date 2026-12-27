import WeightedShift
import Recurrence

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# Evaluating the shifted Appell recurrence at a zero

At a real zero of P_k we show that P_{k-1} and P_{k+1} have
strictly opposite signs. This also excludes any common zeros.
-/

open Shift

variable {K : ℂ⟦X⟧} {t x a q : ℝ} {k : ℕ}

def scale (k : ℕ) (a : ℝ) (i : ℕ) : ℝ := a^i * k.descFactorial i

def jet (K : ℂ⟦X⟧) (k : ℕ) (t x a : ℝ) : Seq :=
  fun i => scale k a i * value K (k-i) t x

def perturbation (K : ℂ⟦X⟧) (a : ℝ) (j : ℕ) : ℝ := a * drift K j / a^j

def H (k : ℕ) (t a : ℝ) := ((k:ℝ)+1) * a^2 / t

lemma jet_support (K : ℂ⟦X⟧) (k : ℕ) (t x a : ℝ) : Support k (jet K k t x a) := by
  intro i hi
  simp [jet, scale, Nat.descFactorial_of_lt hi]

lemma jet_last (h : Standard K) (k : ℕ) (t x : ℝ) (ha : 0 < a) :
    jet K k t x a k ≠ 0 := by
  have hf : 0 < (k.factorial:ℝ) := by positivity
  simp only [jet, scale, Nat.sub_self, Nat.descFactorial_self, value_zero h, mul_one]
  positivity

lemma scale_add (k i j : ℕ) (a : ℝ) :
    scale k a (i+j) = scale k a i * a^j * (k-i).descFactorial j := by
  have he := Nat.descFactorial_mul_descFactorial (n := k) (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at he
  rw [scale, scale, pow_add, ← he, Nat.cast_mul]
  ring

lemma act_jet (K : ℂ⟦X⟧) (k : ℕ) (t x : ℝ) (ha : 0 < a) (i : ℕ) :
    act k (perturbation K a) (jet K k t x a) i =
      a * scale k a i * (∑ j ∈ range (k-i+1),
        drift K j * (k-i).descFactorial j * value K (k-i-j) t x) := by
  rw [act, sum_subset (show range (k-i+1) ⊆ range (k+1) from
      range_mono (by omega)) (f := fun j => drift K j * (k-i).descFactorial j *
        value K (k-i-j) t x) ?_, Finset.mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    rw [perturbation, jet, scale_add, ← Nat.sub_sub]
    field_simp
  · intro j _ hj
    simp only [mem_range] at hj
    simp [Nat.descFactorial_of_lt (show k-i < j by omega)]

lemma up_jet (K : ℂ⟦X⟧) (k : ℕ) (t x a : ℝ) (i : ℕ) (hi : i ≤ k) :
    H k t a * up k (jet K k t x a) i =
      a / t * scale k a i * value K (k-i+1) t x -
        (if i = 0 then a/t * value K (k+1) t x else 0) := by
  rcases i with _|i
  · simp [up, scale]
  simp only [H, up, jet, scale, Nat.succ_ne_zero, ite_false, sub_zero,
    Nat.add_sub_cancel, show k - (i+1) + 1 = k-i by omega, pow_succ,
    Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show i ≤ k by omega), Nat.cast_succ]
  have he : (k:ℝ)+1-(i+1) = (k:ℝ)-i := by ring
  have hne : (k:ℝ)+1 ≠ 0 := by positivity
  rw [he]
  by_cases ht : t = 0
  · simp [ht]
  field_simp

lemma jet_recurrence (h : Standard K) (ha : RealDrift K) (ht : 0 < t) (hp : 0 < a)
    (x : ℝ) (k i : ℕ) (hi : i ≤ k) :
    act k (perturbation K a) (jet K k t x a) i + H k t a * up k (jet K k t x a) i =
      a/t*x * jet K k t x a i + (if i = 0 then -(a/t)*value K (k+1) t x else 0) := by
  rw [act_jet K k t x hp, up_jet K k t x a i hi, value_raising h ha (k-i), jet]
  split_ifs <;> field_simp <;> ring

/-- Bound on the derivative coefficients for this degree. -/
def CoefficientControl (K : ℂ⟦X⟧) (k : ℕ) (a q : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ k → |drift K j| ≤ (a*q)^(j-1)

theorem jet_sign (h : Standard K) (ha : RealDrift K) (ht : 0 < t) (hp : 0 < a)
    (hk : 1 ≤ k) (hq : 0 ≤ q) (hq' : q < 1)
    (hb : H k t a + 1 / (1-q)^2 ≤ 2) (hc : CoefficientControl K k a q)
    (hx : value K k t x = 0) :
    0 < value K (k-1) t x * (-value K (k+1) t x) := by
  have h1 : perturbation K a 1 = 1 := by simp [perturbation, drift_one h, hp.ne']
  have hf : ∀ j, 2 ≤ j → j ≤ k → |perturbation K a j| ≤ q^(j-1) := by
    intro j hj hj'
    rw [perturbation, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (pow_pos hp j),
      div_le_iff₀ (pow_pos hp j)]
    apply (mul_le_mul_of_nonneg_left (hc j hj hj') hp.le).trans
    rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), mul_comm]
  have hn : 0 < H k t a := by unfold H; positivity
  have hv : jet K k t x a 0 = 0 := by simp [jet, hx]
  have hu := strict_residual hk (jet_support K k t x a) hv (jet_last h k t x hp)
    h1 hf hq hq' hn hb (jet_recurrence h ha ht hp x k)
  rw [jet, scale, pow_one, Nat.descFactorial_one] at hu
  have he : 0 < (a * (k:ℝ) * (a/t)) := by have : 0 < k := hk; positivity
  apply pos_of_mul_pos_right _ he.le
  convert hu using 1
  ring

end Appell
