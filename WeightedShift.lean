import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

/-!
# A weighted shift argument in real coordinates

All finite sums run over 0,...,k. A right shift has weights
(k+1-i)/(k+1). Its adjoint is a left shift on sequences supported
in this range. The slight asymmetry on the orthogonal complement of
the first coordinate will provide the strictly positive term.
-/

namespace Shift

abbrev Seq := ℕ → ℝ
def D (u : Seq) : Seq := fun i => u (i+1)
def up (k : ℕ) (u : Seq) : Seq := fun i =>
  if i = 0 then 0 else ((k:ℝ)+1-i)/((k:ℝ)+1) * u (i-1)
def weight (k i : ℕ) : ℝ := ((k:ℝ)+1)^i / (k.descFactorial i:ℝ)
def dot (k : ℕ) (u v : Seq) : ℝ :=
  ∑ i ∈ range (k+1), weight k i * (u i * v i)
def energy (k : ℕ) (u : Seq) : ℝ := dot k u u
def Support (k : ℕ) (u : Seq) : Prop := ∀ i : ℕ, k < i → u i = 0
def sub (u v : Seq) (a : ℝ) : Seq := fun i => u i - a * v i

variable {k : ℕ} {u : Seq}

lemma weight_nonneg (k i : ℕ) : 0 ≤ weight k i := by
  unfold weight
  positivity

lemma weight_pos {i : ℕ} (hi : i ≤ k) : 0 < weight k i := by
  have h : 0 < (k.descFactorial i:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hi
  unfold weight
  positivity

lemma weight_step {i : ℕ} (hi : i < k) :
    weight k (i+1) * (((k:ℝ)+1-(↑(i+1:ℕ):ℝ))/((k:ℝ)+1)) = weight k i := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hdiff : 0 < (k:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  have hprev : 0 < (k.descFactorial i:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hi.le
  rw [weight, weight, Nat.descFactorial, Nat.cast_mul, Nat.cast_sub hi.le, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp
  ring

lemma dot_comm (k : ℕ) (u v : Seq) : dot k u v = dot k v u := by
  unfold dot
  exact sum_congr rfl fun i _ => by rw [mul_comm (u i) (v i)]

lemma dot_sub (k : ℕ) (u v w : Seq) (a : ℝ) :
    dot k u (sub v w a) = dot k u v - a * dot k u w := by
  unfold dot sub
  rw [Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma sub_dot (k : ℕ) (u v w : Seq) (a : ℝ) :
    dot k (sub v w a) u = dot k v u - a * dot k w u := by
  rw [dot_comm, dot_sub, dot_comm k u v, dot_comm k u w]

lemma energy_nonneg (k : ℕ) (u : Seq) : 0 ≤ energy k u := by
  unfold energy dot
  exact sum_nonneg fun i _ => mul_nonneg (weight_nonneg k i) (mul_self_nonneg (u i))

lemma energy_pos (hk : u k ≠ 0) : 0 < energy k u := by
  unfold energy dot
  apply sum_pos' (fun i _ => mul_nonneg (weight_nonneg k i) (mul_self_nonneg (u i)))
  exact ⟨k, mem_range.mpr (by omega), mul_pos (weight_pos le_rfl) (mul_self_pos.mpr hk)⟩

lemma shift_adjoint {v : Seq} (hu : Support k u) :
    dot k (D u) v = dot k u (up k v) := by
  unfold dot
  rw [sum_range_succ, sum_range_succ' (fun i => weight k i * (u i * up k v i))]
  simp only [D, hu (k+1) (by omega), zero_mul, mul_zero, add_zero, up, ite_true,
    Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  refine sum_congr rfl fun i hi => ?_
  rw [← weight_step (mem_range.mp hi)]
  ring

lemma support_up (hu : Support k u) : Support k (up k u) := by
  intro i hi
  by_cases h : i = k+1
  · subst i
    simp [up]
  · simp [up, hu (i-1) (by omega)]

lemma support_D (hu : Support k u) : Support k (D u) :=
  fun i hi => hu _ (by omega)

lemma shift_contraction (hu : Support k u) : energy k (D u) ≤ energy k u := by
  rw [energy, energy, shift_adjoint hu]
  unfold dot
  apply sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg k i)
  rw [up]
  split_ifs with he
  · rw [mul_zero]
    exact mul_self_nonneg _
  · have hn : (0:ℝ) < k + 1 := by positivity
    have hle : ((k:ℝ)+1-i) / ((k:ℝ)+1) ≤ 1 :=
      (div_le_one hn).mpr (sub_le_self _ (by positivity))
    rw [D, Nat.sub_add_cancel (by omega), mul_left_comm]
    exact mul_le_of_le_one_left (mul_self_nonneg _) hle

lemma commutator (hu : Support k u) (h0 : u 0 = 0) :
    energy k (D u) - energy k (up k u) = energy k u / ((k:ℝ)+1) := by
  rw [energy, energy, shift_adjoint hu, ← shift_adjoint (support_up hu),
    dot_comm k (D (up k u)) u]
  unfold energy dot
  rw [← sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : i = 0
  · subst i; simp [h0]
  simp only [D, up, he, ite_false, Nat.succ_ne_zero, Nat.sub_add_cancel
    (show 1 ≤ i by omega), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma energy_sub (k : ℕ) (u v : Seq) (a : ℝ) :
    energy k (sub u v a) = energy k u - 2*a*dot k u v + a^2 * energy k v := by
  unfold energy
  rw [dot_sub, sub_dot, sub_dot, dot_comm k v u]
  ring

lemma twice_dot_abs (k : ℕ) (u v : Seq) :
    2 * |dot k u v| ≤ energy k u + energy k v := by
  have ha := energy_nonneg k (sub u v 1)
  have hb := energy_nonneg k (sub u v (-1))
  rw [energy_sub] at ha hb
  rcases le_total 0 (dot k u v) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

lemma dot_shift (hu : Support k u) :
    |dot k (D u) u| ≤ energy k u := by
  linarith [twice_dot_abs k (D u) u, shift_contraction hu]

def offset (j : ℕ) (u : Seq) : Seq := fun i => u (i+j)

lemma energy_offset (hu : Support k u) (j : ℕ) :
    energy k (offset j u) ≤ energy k u := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hs : Support k (offset j u) := fun i hi => hu _ (by omega)
    have he : offset (j+1) u = D (offset j u) := by
      funext i
      unfold offset D
      rw [show i + (j+1) = i + 1 + j by omega]
    rw [he]
    exact (shift_contraction hs).trans ih

lemma dot_offset {d : Seq} {a : ℝ} (hd : d = sub (D u) u a)
    (ha : |a| ≤ 1) (hs : Support k d) (ho : dot k d u = 0) (j : ℕ) :
    |dot k d (offset j u)| ≤ (j:ℝ) * energy k d := by
  induction j with
  | zero => rw [show offset 0 u = u from rfl, ho]; simp
  | succ j ih =>
    have he : offset j d = sub (offset (j+1) u) (offset j u) a := by
      rw [hd]
      funext i
      unfold offset sub D
      rw [Nat.add_assoc]
    have hde := twice_dot_abs k d (offset j d)
    have hbd : |dot k d (offset j d)| ≤ energy k d := by
      linarith [energy_offset hs j]
    have hi : dot k d (offset (j+1) u) =
        dot k d (offset j d) + a * dot k d (offset j u) := by
      rw [he, dot_sub, sub_add_cancel]
    rw [hi]
    apply (abs_add_le _ _).trans
    rw [abs_mul, Nat.cast_succ]
    have hb := mul_le_of_le_one_left (abs_nonneg (dot k d (offset j u))) ha
    linarith

lemma projection (hu : Support k u) (h0 : u 0 = 0) (hu' : u k ≠ 0) :
    ∃ d : Seq, d 0 = u 1 ∧ dot k d u = 0 ∧ 0 < energy k d ∧
      dot k d (D u) = energy k d ∧ -energy k d < dot k d (up k u) ∧
      ∀ j, |dot k d (offset j u)| ≤ (j:ℝ) * energy k d := by
  have hE := energy_pos hu'
  let a := dot k (D u) u / energy k u
  let d := sub (D u) u a
  let e := sub (up k u) u a
  have hs : Support k d := by
    intro i hi
    simp only [d, sub, (support_D hu i hi), hu i hi, mul_zero, sub_zero]
  have ha : |a| ≤ 1 := by
    dsimp only [a]
    rw [abs_div, abs_of_pos hE, div_le_one hE]
    exact dot_shift hu
  have ho : dot k d u = 0 := by
    dsimp only [d,a]
    rw [sub_dot, show dot k u u = energy k u by rfl, div_mul_cancel₀ _ hE.ne', sub_self]
  have hs' : energy k e < energy k d := by
    dsimp only [d,e]
    have hsdu : dot k (up k u) u = dot k (D u) u := by
      rw [dot_comm k (up k u), ← shift_adjoint hu]
    rw [energy_sub, energy_sub, hsdu]
    have hp : 0 < energy k u / ((k:ℝ)+1) := by positivity
    linarith [commutator hu h0]
  have hpos := lt_of_le_of_lt (energy_nonneg _ _) hs'
  refine ⟨d, ?_, ho, hpos, ?_, ?_, dot_offset rfl ha hs ho⟩
  · simp [d, sub, D, h0]
  · change _ = dot k d (sub (D u) u a)
    rw [dot_sub, ho, mul_zero, sub_zero]
  · have hd : dot k d e = dot k d (up k u) := by
      dsimp only [e]; rw [dot_sub, ho, mul_zero, sub_zero]
    rw [← hd]
    linarith [twice_dot_abs k d e, neg_le_abs (dot k d e)]

def act (k : ℕ) (b : ℕ → ℝ) (u : Seq) : Seq :=
  fun i => ∑ j ∈ range (k+1), b j * u (i+j)

lemma dot_act (k : ℕ) (b : ℕ → ℝ) (u d : Seq) :
    dot k d (act k b u) =
      ∑ j ∈ range (k+1), b j * dot k d (offset j u) := by
  unfold dot act offset
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

/-- The norm bound for the terms starting at the second shift. -/
lemma tail_control {b : ℕ → ℝ} {d : Seq} {q : ℝ}
    (hd : ∀ j, |dot k d (offset j u)| ≤ (j:ℝ) * energy k d)
    (hq : 0 ≤ q) (ht : ∀ j, 2 ≤ j → j ≤ k → |b j| ≤ q^(j-1)) :
    -(∑ j ∈ range (k+1), if 2 ≤ j then (j:ℝ)*q^(j-1) else 0) * energy k d ≤
      ∑ j ∈ range (k+1), if 2 ≤ j then b j * dot k d (offset j u) else 0 := by
  rw [neg_mul, Finset.sum_mul, ← sum_neg_distrib]
  apply sum_le_sum
  intro j hj
  split_ifs with h
  · have hl := mul_le_mul (ht j h (Nat.le_of_lt_succ (mem_range.mp hj)))
      (hd j) (abs_nonneg _) (pow_nonneg hq _)
    rw [← abs_mul] at hl
    linarith [neg_le_abs (b j * dot k d (offset j u))]
  · simp

lemma dot_act_lower {b : ℕ → ℝ} {d : Seq} {q : ℝ}
    (hk : 1 ≤ k) (h1 : b 1 = 1) (hdu : dot k d u = 0)
    (hdD : dot k d (D u) = energy k d)
    (hd : ∀ j, |dot k d (offset j u)| ≤ (j:ℝ) * energy k d)
    (hq : 0 ≤ q) (ht : ∀ j, 2 ≤ j → j ≤ k → |b j| ≤ q^(j-1)) :
    (1 - ∑ j ∈ range (k+1), if 2 ≤ j then (j:ℝ)*q^(j-1) else 0) * energy k d ≤
      dot k d (act k b u) := by
  have he (j : ℕ) :
      b j * dot k d (offset j u) =
      (if j = 1 then energy k d else 0) +
      (if 2 ≤ j then b j * dot k d (offset j u) else 0) := by
    by_cases hj : 2 ≤ j
    · simp [hj, show j ≠ 1 by omega]
    interval_cases j
    · rw [show offset 0 u = u from rfl]; simp [hdu]
    · rw [show offset 1 u = D u from rfl]; simp [h1, hdD]
  rw [dot_act]
  conv_rhs => arg 2; ext j; rw [he]
  rw [sum_add_distrib, Finset.sum_ite_eq' _ 1, ite_eq_left (mem_range.mpr (by omega))]
  linarith [tail_control hd hq ht]

lemma geometric_tail {q : ℝ} (hk : 1 ≤ k) (hq : 0 ≤ q) (hq' : q < 1) :
    (∑ j ∈ range (k+1), if 2 ≤ j then (j:ℝ) * q^(j-1) else 0)
    ≤ 1 / (1-q)^2 - 1 := by
  have hp : 0 < 1-q := by linarith
  suffices (∑ j ∈ range (k+1), if 2 ≤ j then (j:ℝ) * q^(j-1) else 0)
      = 1 / (1-q)^2 - 1 - q^k * ((k:ℝ) + 1 - k*q) / (1-q)^2 by
    rw [this]
    apply sub_le_self
    have he : 0 ≤ (k:ℝ) + 1 - k*q := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  induction k, hk using Nat.le_induction with
  | base =>
    simp [sum_range_succ]
    field_simp
    ring
  | succ k hk ih =>
    rw [sum_range_succ, ih, ite_eq_left (by omega), Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
    field_simp
    ring

/-- Projecting a recurrence onto the first shifted direction gives
the sign of its residual at the first coordinate. -/
theorem strict_residual {b : ℕ → ℝ} {q H x y : ℝ}
    (hk : 1 ≤ k) (hu : Support k u) (h0 : u 0 = 0) (hlast : u k ≠ 0)
    (h1 : b 1 = 1) (ht : ∀ j, 2 ≤ j → j ≤ k → |b j| ≤ q^(j-1))
    (hq : 0 ≤ q) (hq' : q < 1) (hh : 0 < H) (hb : H + 1 / (1-q)^2 ≤ 2)
    (hrec : ∀ i ≤ k, act k b u i + H * up k u i =
      x * u i + (if i = 0 then y else 0)) :
    0 < u 1 * y := by
  obtain ⟨d,hd0,ho,he,hD,hup,hd⟩ := projection hu h0 hlast
  have hact := dot_act_lower hk h1 ho hD hd hq ht
  have hp : H * energy k d ≤ dot k d (act k b u) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ he.le) hact
    linarith [geometric_tail hk hq hq']
  have hdot : dot k d (act k b u) + H * dot k d (up k u) =
      x * dot k d u + u 1 * y := by
    have hsum :
        (∑ i ∈ range (k+1), weight k i * (d i * (if i = 0 then y else 0))) = u 1 * y := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp [hd0, weight]
      · intro i _ hi
        simp [hi]
    rw [← hsum]
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have ha := hrec i (Nat.le_of_lt_succ (mem_range.mp hi))
    linear_combination weight k i * d i * ha
  rw [ho] at hdot
  linarith [mul_lt_mul_of_pos_left hup hh]

end Shift

end Appell
