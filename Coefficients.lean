import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Positivity

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

/-!
# Two coefficient estimates used in the finite grid argument
-/

lemma coefficient_on_circle (p : ℂ[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖p.eval z‖ ≤ M) (k : ℕ) :
    ‖p.coeff k‖ ≤ M / r ^ k := by
  have hd (j : ℕ) : iteratedDeriv j (fun z => p.eval z) =
      fun z => (derivative^[j] p).eval z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      ext z : 1
      exact ((derivative^[j] p).hasDerivAt z).deriv
  have hu := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (f := fun z => p.eval z) (C := M)
    k hr p.differentiable.diffContOnCl (fun z hz => h z (by simpa [Metric.mem_sphere] using hz))
  simp only [hd] at hu
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hu
  rw [mul_div_assoc] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

lemma linear_coefficient (p : ℂ[X]) (h0 : p.eval 0 = 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) :
    ‖p.coeff 1‖ ≤ (p.natDegree : ℝ) := by
  have hp : p ≠ 0 := by
    intro he
    simp [he] at h0
  have hs := IsAlgClosed.splits p
  have he := hs.eval_derivative_div_eval_of_ne_zero (h 0 (by simp))
  rw [h0, div_one, ← coeff_zero_eq_eval_zero, coeff_derivative] at he
  simp only [zero_add, Nat.cast_zero, mul_one] at he
  rw [he]
  suffices ∀ s : Multiset ℂ, (∀ z ∈ s, 1 ≤ ‖z‖) →
      ‖(s.map fun z => 1 / ((0:ℂ) - z)).sum‖ ≤ (s.card : ℝ) by
    rw [← splits_iff_card_roots.mp hs]
    apply this
    intro z hz
    exact le_of_not_ge fun hz' => h z hz' ((mem_roots hp).mp hz)
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    intro hg
    have hz := hg z (by simp)
    have ht := ih fun w hw => hg w (Multiset.mem_cons_of_mem hw)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    apply (norm_add_le _ _).trans
    rw [add_comm (s.card : ℝ)]
    refine add_le_add ?_ ht
    rw [norm_div, norm_one, zero_sub, norm_neg]
    exact div_le_self (by norm_num) hz

end Appell
