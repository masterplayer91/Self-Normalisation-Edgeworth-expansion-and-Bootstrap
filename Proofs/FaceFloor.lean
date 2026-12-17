import FittedFace
open MeasureTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FittedTaylor

/-- Choosing a polynomial frequency window and the width 1/m gives the
explicit fixed-dimensional square-moment floor in the C² moving-face bound. -/
theorem face_floor (n:ℕ)(hn:0<n)(c b R:ℝ)(hc:0<c)(hb:0<b)(hR:(n:ℝ)^2≤R):
    Real.exp (-c*((n:ℝ)*(2*b)^2))+2*Real.exp 8/Real.exp (4*((1/(n:ℝ))*((R/2)*Real.sqrt n)))≤
      ((c*(2*b)^2)⁻¹+2*Real.exp 8)/(n:ℝ):=by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have root:1≤Real.sqrt (n:ℝ):=by simpa using Real.sqrt_le_sqrt n1
  have c2:0<c*(2*b)^2:=by positivity
  have x:0<c*((n:ℝ)*(2*b)^2):=by positivity
  have e1:Real.exp (-c*((n:ℝ)*(2*b)^2))≤(c*(2*b)^2)⁻¹/(n:ℝ):=by
    rw [neg_mul,Real.exp_neg]
    have bnd:c*((n:ℝ)*(2*b)^2)≤Real.exp (c*((n:ℝ)*(2*b)^2)):=by linarith [Real.add_one_le_exp (c*((n:ℝ)*(2*b)^2))]
    apply (inv_anti₀ x bnd).trans_eq
    field_simp;ring
  have rn:R≤R*Real.sqrt n:=by nlinarith only [mul_le_mul_of_nonneg_left root ((sq_nonneg (n:ℝ)).trans hR)]
  have v:(n:ℝ)≤4*((1/(n:ℝ))*((R/2)*Real.sqrt n)):=by
    rw [show 4*((1/(n:ℝ))*((R/2)*Real.sqrt n))=2*(R*Real.sqrt n)/(n:ℝ) by ring,le_div_iff₀ np]
    nlinarith
  have ez:(n:ℝ)≤Real.exp (4*((1/(n:ℝ))*((R/2)*Real.sqrt n))):=by linarith [Real.add_one_le_exp (4*((1/(n:ℝ))*((R/2)*Real.sqrt n)))]
  rw [add_div]
  exact add_le_add e1 (div_le_div_of_nonneg_left (by positivity) np ez)
end SelfNormalized.FittedTaylor
