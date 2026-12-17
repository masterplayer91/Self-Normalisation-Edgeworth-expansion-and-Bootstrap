import MixBoundFrame
import ShortCenterScalars
/-! Integrable envelopes uniform over the augmented state, with scalar
evaluations of the gradient first. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Matrix ContDiff

variable {p : ℕ} {κ K : ℝ}

namespace Density
variable {k : ℕ} {a C : ℝ} {f : Vec p → ℝ}


theorem tail_arithmetic {a x y L : ℝ} (ap : 0 < a) (bd : y ≤ 2*(x+L)) :
    -a*x ≤ a*L + -(a/2)*y := by
  linarith [mul_le_mul_of_nonneg_left bd ap.le]

theorem arg_bound (s : ℕ) (w : State p) (ap : 0 < a) (h : Fall k a C f) :
    ∃ M : Vec p → ℝ, Integrable M ∧ ∀ u y, ‖f (xarg s w y u)‖ ≤ M y := by
  obtain ⟨D,hd,hs⟩ := scalar_reg p s 0
  let L := D + ‖w.1‖
  have dn : 0 ≤ D := zero_le_one.trans hd
  have ln : 0 ≤ L := by unfold L; positivity
  refine ⟨_, (exp_tail (p:=p) (a:=a/2) (by positivity)).const_mul (C*exp (a*L)), ?_⟩
  intro u y
  have bd : ‖y‖ ≤ 2*(‖xarg s w y u‖+L) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have h1 := norm_le_pi_norm (xarg s w y u) i
    have h2 : ‖offset s w u i‖ ≤ L := by
      apply (norm_add_le _ _).trans
      rw [Real.norm_eq_abs]
      exact add_le_add ((hs w i).1.bound u) (norm_le_pi_norm _ _)
    have h3 := norm_add_le (xarg s w y u i) (offset s w u i)
    have e : xarg s w y u i + offset s w u i = scale w u i * y i := sub_add_cancel _ _
    rw [e,norm_mul,Real.norm_eq_abs (scale w u i),abs_of_pos
      (show 0 < scale w u i from Shield.pos _)] at h3
    have ge : 1/2 ≤ scale w u i := Shield.denom_ge _
    nlinarith [mul_le_mul_of_nonneg_right ge (norm_nonneg (y i))]
  have cn : 0 ≤ C := by simpa using (norm_nonneg _).trans (h.bound 0)
  apply (h.bound _).trans
  rw [mul_assoc,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (tail_arithmetic ap bd)) cn

theorem coeff_bound (s : ℕ) (w v : State p) (j : Fin p) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u, ‖coeffA w v j u‖ ≤ R ∧ ‖coeffB s w v j u‖ ≤ R := by
  obtain ⟨D,hd,hs⟩ := scalar_reg p s 0
  have dn : 0 ≤ D := le_trans zero_le_one hd
  let A := D * ‖v.2 j‖
  let T := A * (D + ‖w.1 j‖) + D * ‖v.1 j‖
  have an : 0 ≤ A := by unfold A; positivity
  have tn : 0 ≤ T := by unfold T; positivity
  refine ⟨A+T,by positivity,?_⟩
  intro u
  have ha : ‖coeffA w v j u‖ ≤ A := by
    rw [coeffA,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hs w j).2.2.bound u) (norm_nonneg _)
  refine ⟨ha.trans (le_add_of_nonneg_right tn), le_trans ?_ (le_add_of_nonneg_left an)⟩
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  refine add_le_add (mul_le_mul ha ?_ (norm_nonneg _) an)
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  · apply (norm_add_le _ _).trans
    rw [Real.norm_eq_abs]
    exact add_le_add ((hs w j).1.bound u) le_rfl
  · rw [Real.norm_eq_abs]
    exact (hs w j).2.1.bound u

def qTerm (s : ℕ) (w v : State p) (f : Vec p → ℝ) (j : Fin p) (u : State p) (y : Vec p) :=
  coeffA w v j u * weighted f j (xarg s w y u) + coeffB s w v j u * part f j (xarg s w y u)

theorem qTerm_bound (s : ℕ) (w v : State p) (ap : 0 < a) (cn : 0 ≤ C)
    (h : Fall (k+1) a C f) (j : Fin p) :
    ∃ M : Vec p → ℝ, Integrable M ∧ ∀ u y, ‖qTerm s w v f j u y‖ ≤ M y := by
  obtain ⟨A,ai,ab⟩ := arg_bound s w (half_pos ap) (h.weighted ap cn j)
  obtain ⟨B,bi,bb⟩ := arg_bound s w ap (h.part j)
  obtain ⟨R,rn,rb⟩ := coeff_bound s w v j
  refine ⟨_, (ai.const_mul R).add (bi.const_mul R),?_⟩
  intro u y
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (rb u).1 (ab u y) (norm_nonneg _) rn)
    (mul_le_mul (rb u).2 (bb u y) (norm_nonneg _) rn)

theorem qTerm_int (s : ℕ) (w v : State p) (ap : 0 < a) (cn : 0 ≤ C)
    (h : Fall (k+1) a C f) (j : Fin p) (u : State p) : Integrable (qTerm s w v f j u) := by
  exact ((frame_int s w u (half_pos ap) (h.weighted ap cn j)).const_mul (coeffA w v j u)).add
    ((frame_int s w u ap (h.part j)).const_mul (coeffB s w v j u))

theorem qTerm_eval (s : ℕ) (w v : State p) (ap : 0 < a) (cn : 0 ≤ C)
    (h : Fall (k+1) a C f) (j : Fin p) (u : State p) (B : Set (Vec p)) :
    (∫ y in B, qTerm s w v f j u y) =
    coeffA w v j u * frame s w B (weighted f j) u + coeffB s w v j u * frame s w B (part f j) u := by
  unfold qTerm frame
  have i1 := (frame_int s w u (half_pos ap) (h.weighted ap cn j)).const_mul (coeffA w v j u)
  have i2 := (frame_int s w u ap (h.part j)).const_mul (coeffB s w v j u)
  rw [integral_add i1.restrict i2.restrict,integral_const_mul,integral_const_mul]

end Density
end SelfNormalized.FixedEndpoint.Mixed
