import SelfNormalized.Section837Coverage

open Real MeasureTheory ProbabilityTheory Finset Filter Set
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
set_option maxHeartbeats 2500000

-- Reuse Theorem43SingleSigns, Section817Motion, Section817MotionGap,
-- Section821MovedWidth, Section821Intervals and Section821Observed.
namespace TwoSided
variable {α : Type*} [MeasurableSpace α]
structure Charge (μ:Measure α) (f:α→ℝ) (b:ℝ) : Prop where
  meas : Measurable f
  nn : ∀x,0≤f x
  int : Integrable f μ
  est : (∫x,f x ∂μ)≤b

end TwoSided
namespace EvenFit.Motion
open TwoSided
variable {α : Type*} [MeasurableSpace α]
structure Score (P:ProbabilityMeasure α) (h:α→ℝ) (L:ℝ) : Prop where
  meas:Measurable h
  int:Integrable h (P:Measure α)
  zero:(∫y,h y ∂(P:Measure α))=0
  second:Charge (P:Measure α) (fun y=>h y^2) L
def cushion (ρ:ℝ):=(1-ρ)/2

end EvenFit.Motion
namespace EvenFit.Moving
open Motion
variable {p m : ℕ}
def weight (A ρ u:ℝ):=3+(1+A)/cushion ρ + (2*u*(1+A)/cushion ρ)^2

def mesh (n p:ℕ) (A ρ u:ℝ):=weight A ρ u*logSize n p^2/n
def shift (n:ℕ) (f:Vec p→ℝ) (x:Rows m p):=√(logSize n p)*(∑i,f (x i))/n
def Guard (n:ℕ) (A γ u s:ℝ) (f:Vec p→ℝ) (w:Rows m p→ℝ):Prop:=
    ∀x, (1+|s|)*(shift n f x)^2 ≤ w x ∧ mesh n p A γ u≤w x

end EvenFit.Moving
namespace Calibration.Base
/-- Exponentially tilting a sum is exactly iid sampling from the one-row tilt. -/
theorem sample_tilt_eq {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (g:α→ℝ) (gm:Measurable g) {L:ℝ} (cap:∀x,|g x|≤L) (n:ℕ) :
    (sample P n).tilted (fun x=>∑i,g (x i)) = sample (rowTilt P g gm cap) n := by
  let μ:Measure α:=P
  let Z:=∫x,exp (g x) ∂μ
  let f:=fun x=>exp (g x)/Z
  let fi:Integrable f μ:=by
    apply Integrable.div_const
    apply (integrable_const (exp L)).mono' gm.exp.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (cap x))
  letI:IsProbabilityMeasure (μ.withDensity (fun x=>ENNReal.ofReal (f x))):=
    (rowTilt P g gm cap).2
  let ms:∀_:Fin n,MeasureSpace α:=fun _=>⟨μ⟩
  have factor : (∫x,exp (∑i,g (x i)) ∂sample P n)=Z^n:=by
    simp_rw [Real.exp_sum]
    have h:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>α)
      (fun _ x=>exp (g x)) ms (fun _=>inferInstanceAs (SigmaFinite μ))
    change (∫x,∏i,exp (g (x i)) ∂sample P n) = ∏_:Fin n,Z at h
    simpa only [prod_const,card_univ,Fintype.card_fin] using h
  change (sample P n).tilted _=Measure.pi (fun _:Fin n=>μ.withDensity (fun x=>ENNReal.ofReal (f x)))
  rw [product_density μ f (gm.exp.div_const _) fi (fun x=>div_nonneg (exp_nonneg _) (integral_nonneg fun _=>exp_nonneg _)) n,Measure.tilted,factor]
  congr 1;funext x
  simp [f,prod_div_distrib,←Real.exp_sum]

#print axioms sample_tilt_eq
end Calibration.Base
end OrdinaryWildThreeHalves
