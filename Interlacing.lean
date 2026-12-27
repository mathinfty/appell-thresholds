import JetSign
import Coefficients
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Separable

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Appell

open scoped PowerSeries

/-!
# The interlacing step

At every zero of p the residue of (Xp-q)/p is strictly positive.
Taking imaginary parts in its Lagrange expansion excludes nonreal zeros
of q. Since the derivative of q is a nonzero multiple of p, q is separable.
-/

def Good (p : ℂ[X]) : Prop := p.Separable ∧ ∀ z : ℂ, p.eval z = 0 → z.im = 0

variable {p q : ℂ[X]} {K : ℂ⟦X⟧} {t : ℝ} {k : ℕ}

lemma Good.card (hp : Good p) :
    p.roots.toFinset.card = p.natDegree :=
  (Multiset.toFinset_card_of_nodup (nodup_roots hp.1)).trans
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))

lemma Good.nodal (hp : Good p) (hm : p.Monic) :
    p = Lagrange.nodal p.roots.toFinset id := by
  classical
  change p = ∏ z ∈ p.roots.toFinset, (X - C z)
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots hp.1).dedup]
  exact (IsAlgClosed.splits p).eq_prod_roots_of_monic hm

lemma ofReal_re {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext rfl (by simpa using h.symm)

lemma Good.admissible (h : Standard K) (hp : Good (polynomial K k t)) :
    Admissible K k t := by
  classical
  let s := (polynomial K k t).roots.toFinset
  have H := polynomial_monic h k t
  have hs : Fintype.card s = k := by
    rw [Fintype.card_coe]
    exact hp.card.trans H.2
  let e := (Fintype.equivFinOfCardEq hs).symm
  refine ⟨fun i => (e i).val.re, ?_⟩
  rw [hp.nodal H.1]
  change ∏ z ∈ s, (X - C z) = _
  rw [← s.prod_attach]
  symm
  apply Fintype.prod_equiv e
  intro i
  rw [ofReal_re (hp.2 _ ((mem_roots H.1.ne_zero).mp
    (Multiset.mem_toFinset.mp (e i).property)))]

lemma polynomial_centered (h : Standard K) (n : ℕ) (t : ℝ) :
    (polynomial K (n+1) t).coeff n = 0 := by
  rw [polynomial, finsetSum_coeff, sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [← C_mul_X_pow_eq_monomial, (symbol_initial h t).2.1]
  · intro i hii hi
    have := mem_range.mp hii
    rw [← C_mul_X_pow_eq_monomial, coeff_C_mul_X_pow, ite_eq_right (by omega)]

lemma difference_degree (h : Standard K) (hk : 1 ≤ k) (t : ℝ) :
    (X * polynomial K k t - polynomial K (k+1) t).degree < (k : WithBot ℕ) := by
  obtain ⟨hp,hd⟩ := polynomial_monic h k t
  obtain ⟨hq,he⟩ := polynomial_monic h (k+1) t
  rw [degree_lt_iff_coeff_zero, mul_comm X]
  intro j hj
  rw [coeff_sub, sub_eq_zero]
  rcases j with _|j
  · omega
  rw [coeff_mul_X]
  rcases lt_trichotomy j k with hl|rfl|hl
  · have heq : k = j+1 := by omega
    subst k
    rw [polynomial_centered h, polynomial_centered h]
  · have hp1 := hp.coeff_natDegree
    have hq1 := hq.coeff_natDegree
    rw [hd] at hp1
    rw [he] at hq1
    exact hp1.trans hq1.symm
  · rw [coeff_eq_zero_of_natDegree_lt (show (polynomial K k t).natDegree < j by omega),
      coeff_eq_zero_of_natDegree_lt (show (polynomial K (k+1) t).natDegree < j+1 by omega)]

lemma imaginary_residue {x z : ℂ} {u : ℝ} (hx : x.im = 0) (hu : 0 < u) :
    z.im * ((u:ℂ) * (z-x)⁻¹).im ≤ 0 := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_im,
    Complex.sub_im, hx, sub_zero, zero_mul, add_zero]
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
  nlinarith [mul_nonneg hu.le (sq_nonneg z.im)]

lemma interlace (hp : Good p) (hm : p.Monic)
    (hd : (X*p-q).degree < (p.natDegree : WithBot ℕ))
    (hw : ∀ x : ℂ, p.eval x = 0 →
      ∃ u : ℝ, 0 < u ∧ (p.derivative.eval x)⁻¹ * (-q.eval x) = (u:ℂ))
    (hdq : ∀ z, q.derivative.eval z = 0 → p.eval z = 0) :
    Good q := by
  classical
  constructor
  · rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro z
    change q.eval z ≠ 0 ∨ q.derivative.eval z ≠ 0
    apply or_iff_not_imp_right.mpr
    intro h hz
    obtain ⟨u, hu, he⟩ := hw z (hdq z (not_ne_iff.mp h))
    rw [hz, neg_zero, mul_zero] at he
    exact hu.ne (Complex.ofReal_injective (by simpa using he))
  intro z hz
  by_contra h
  let s := p.roots.toFinset
  let b := X*p-q
  have hn : p.eval z ≠ 0 := fun e => h (hp.2 z e)
  have hx : ∀ i ∈ s, p.eval i = 0 :=
    fun i hi => (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hi)
  have hnz : ∀ i ∈ s, z ≠ id i := by
    intro i hi he
    exact hn (he.symm ▸ hx i hi)
  have hi : b = Lagrange.interpolate s id (fun i => b.eval i) :=
    Lagrange.eq_interpolate (Set.injOn_id _) (by rw [show s.card = p.natDegree from hp.card]; exact hd)
  have he : z = ∑ i ∈ s, Lagrange.nodalWeight s id i * (z-i)⁻¹ * b.eval i := by
    apply mul_left_cancel₀ hn
    calc
      p.eval z * z = b.eval z := by simp [b, hz, mul_comm]
      _ = _ := by
        have h0 := congrArg (Polynomial.eval z) hi
        rw [Lagrange.eval_interpolate_not_at_node _ hnz, ← hp.nodal hm] at h0
        exact h0
  have hle : z.im * z.im ≤ 0 := by
    have he' := congrArg Complex.im he
    rw [Complex.im_sum] at he'
    conv => lhs; rhs; rw [he']
    rw [mul_sum]
    apply sum_nonpos
    intro i hi
    obtain ⟨u,hu,hw'⟩ := hw i (hx i hi)
    have hwgt : Lagrange.nodalWeight s id i * b.eval i = (u:ℂ) := by
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi, ← hp.nodal hm]
      simpa [b, hx i hi] using hw'
    rw [mul_right_comm, hwgt]
    exact imaginary_residue (hp.2 i (hx i hi)) hu
  exact (mul_self_pos.mpr h).not_ge hle

lemma polynomial_one (h : Standard K) (t : ℝ) : polynomial K 1 t = X := by
  simp [polynomial, sum_range_succ, (symbol_initial h t).1, (symbol_initial h t).2.1,
    ← C_mul_X_pow_eq_monomial]

lemma good_one (h : Standard K) (t : ℝ) : Good (polynomial K 1 t) := by
  rw [polynomial_one h]
  exact ⟨separable_X, by simp⟩

lemma positive_residue {x y : ℝ} (hx : 0 < x * (-y)) (k : ℕ) :
    ∃ u : ℝ, 0 < u ∧ (((k:ℂ)+1) * (x:ℂ))⁻¹ * (-(y:ℂ)) = (u:ℂ) := by
  refine ⟨(((k:ℝ)+1) * x)⁻¹ * (-y), ?_, by push_cast; rfl⟩
  rw [mul_inv, mul_assoc]
  apply mul_pos (inv_pos.mpr (by positivity))
  rcases (mul_pos_iff.mp hx) with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact mul_pos (inv_pos.mpr h1) h2
  · exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1) h2

theorem good_succ {a r : ℝ} (h : Standard K) (ha : RealDrift K)
    (ht : 0 < t) (hp : 0 < a) (hk : 1 ≤ k) (hr : 0 ≤ r) (hr' : r < 1)
    (hb : H k t a + 1 / (1-r)^2 ≤ 2)
    (hc : CoefficientControl K k a r) (hg : Good (polynomial K k t)) :
    Good (polynomial K (k+1) t) := by
  apply interlace hg (polynomial_monic h k t).1
  · rw [(polynomial_monic h k t).2]
    exact difference_degree h hk t
  · intro z hz
    have hreal := ofReal_re (hg.2 z hz)
    have hx : value K k t z.re = 0 := by simp [value, hreal, hz]
    have hj := jet_sign h ha ht hp hk hr hr' hb hc hx
    rcases k with _|k
    · omega
    rw [polynomial_derivative, eval_mul, eval_C]
    have he (l : ℕ) : (polynomial K l t).eval z = (value K l t z.re:ℂ) :=
      (congrArg (Polynomial.eval · (polynomial K l t)) hreal.symm).trans (eval_real h ha _ _ _)
    rw [he, he]
    exact positive_residue hj k
  · intro z hz
    rw [polynomial_derivative, eval_mul, eval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (Nat.succ_ne_zero k))

end Appell
