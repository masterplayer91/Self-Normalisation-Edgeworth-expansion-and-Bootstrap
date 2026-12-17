import SelfNormalized.Section838FouTilt
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
open Section811

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

/-- Joint Fourier plateau for the recomputed projection under product tilts.
The bound is relative to the mass of the tilt. -/
theorem refit_relative (wt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {I:Finset (Fin n)} {T:ℝ} (g:Geometry (centeredDesign J x) I B T (κ/8))
    (tp:0<T) (y:Vec k) (R:Fin n→ℝ→ℝ) (rm:∀i,Measurable (R i))
    (rs:∀i w,|w|≤B→|R i w|≤3) :
    ‖∫w,(exp (∑i,R i (w i)):ℂ)*
      Complex.exp (((∑ j,refitTrial P F J x t r α w j * y j:ℝ):ℂ)*Complex.I) ∂sample ν n‖ ≤
      (∫w,exp (∑i,R i (w i)) ∂sample ν n)*
        exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2)):=by
  refine tilted_projection wt kp cp gap g tp y R rm rs
    (∑j,shift P F x t r α*y j) (fun i=>∑ j,qRow P F J x t r α j i*y j)
    (fun i=>∑ j,cRow P F x r α i*y j)
    (fun w=>∑j,refitTrial P F J x t r α w j*y j) ?_
  intro w
  simp only [fitted_phase,add_mul,sum_add_distrib,Finset.sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [cubicPhase,project,Finset.sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem axis_plateau (wt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {I:Finset (Fin n)} {T:ℝ} (g:Geometry (centeredDesign J x) I B T (κ/8))
    (tp:0<T) (j:Fin k) (u:ℝ):
    ‖charFun ((sample ν n).map (fun w=>refitTrial P F J x t r α w j)) u‖≤
      exp (-(fitDecay (exp (-2)*c) κ)*min (u^2) (T^2)):=by
  have hm:Measurable (fun w=>refitTrial P F J x t r α w j):=
    (measurable_pi_apply j).comp (continuous_trial P F J x t r α).measurable
  rw [charFun_apply_real,integral_map hm.aemeasurable
    (by apply Continuous.aestronglyMeasurable;fun_prop)]
  have h:=refit_relative P F J x t r α wt kp cp gap g tp (fun l=>if l=j then u else 0)
    (fun _ _=>0) (fun _=>measurable_const) (by intros;simp)
  simpa [energy,mul_ite,ite_pow,mul_comm,mul_left_comm,mul_assoc] using h

end EvenFit.One.Refit
end OrdinaryWildThreeHalves
