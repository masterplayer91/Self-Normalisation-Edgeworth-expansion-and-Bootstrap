import SelfNormalized.Section838FouL1
import SelfNormalized.Section838FouRemove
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

theorem mult_int (wt:weightClass ν B) {E:Type} [NormedAddCommGroup E] {f:Vec n→E}
    (fc:Continuous f):Integrable f (sample ν n):=by
  let S:=Set.pi (Set.univ:Set (Fin n)) (fun _=>Set.Icc (-B) B)
  have h:IsCompact S:=isCompact_univ_pi (fun _=>isCompact_Icc)
  obtain ⟨C,hC⟩:=h.exists_bound_of_continuousOn fc.continuousOn
  refine (integrable_const C).mono' fc.aestronglyMeasurable ?_
  have cap:∀ᵐ w ∂sample ν n,∀j,|w j|≤B:=ae_all_iff.mpr fun j=>
    (sample_row_preserving ν j).quasiMeasurePreserving.ae wt.2.2
  filter_upwards [cap] with w hw
  exact hC w (fun j _=>abs_le.mp (hw j))

def fourier (ν:ProbabilityMeasure ℝ) (R:Fin n→ℝ→ℝ) (ξ:EuclideanSpace ℝ (Fin k)) :=
  ∫w,(exp (∑i,R i (w i)):ℂ)*
    Complex.exp (((∑ j,refitTrial P F J x t r α w j * fitFreq ξ j:ℝ):ℂ)*Complex.I) ∂sample ν n

theorem fourier_cont (wt:weightClass ν B)
    (R:Fin n→ℝ→ℝ) (rc:∀i,Continuous (R i)):
    Continuous (fourier P F J x t r α ν R):=by
  have ct:=continuous_trial P F J x t r α
  unfold fourier
  apply continuous_of_dominated (bound:=fun w=>exp (∑i,R i (w i)))
  · intro ξ
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro ξ
    filter_upwards with w
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  · exact mult_int wt (by fun_prop)
  · filter_upwards with w
    unfold fitFreq
    fun_prop

/-- Gaussian-windowed L¹ control of the actual fitted transform, weighted by
the degree-six energy polynomial needed for the comparison expansion. -/
theorem fourier_L1 (wt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {I:Finset (Fin n)} {T:ℝ} (g:Geometry (centeredDesign J x) I B T (κ/8))
    (tp:0<T) (R:Fin n→ℝ→ℝ) (rc:∀i,Continuous (R i)) (rs:∀i w,|w|≤B→|R i w|≤3)
    (vp:0<v) :
    let f := fun ξ:EuclideanSpace ℝ (Fin k) =>
      ‖fourier P F J x t r α ν R ξ‖*(1+energy (fitFreq ξ))^6*exp (-(2*π^2*v*‖ξ‖^2))
    Integrable f ∧ (∫ ξ,f ξ) ≤
      (∫w,exp (∑i,R i (w i)) ∂sample ν n)*fitCost k (fitDecay (exp (-2)*c) κ) v T:=by
  intro f
  let a:=fitDecay (exp (-2)*c) κ
  let m:=∫w,exp (∑i,R i (w i)) ∂sample ν n
  have mn:0≤m:=integral_nonneg fun _=>exp_nonneg _
  have ap:0<a:=fit_decay_pos (by positivity) kp
  obtain ⟨hi,hv⟩:=fit_delta_L1 k ap vp T
  have hf(ξ:EuclideanSpace ℝ (Fin k)):
      f ξ≤m*(fitDelta a T ξ*exp (-(2*π^2*v*‖ξ‖^2))):=by
    have e:=refit_relative P F J x t r α wt kp cp gap g tp (fitFreq ξ) R (fun i=>(rc i).measurable) rs
    change ‖fourier P F J x t r α ν R ξ‖≤m*exp (-a*min (energy (fitFreq ξ)) (T^2)) at e
    dsimp only [f]
    rw [fit_energy,←mul_assoc m]
    rw [fit_energy,min_comm,neg_mul] at e
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    refine (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq ?_
    unfold fitDelta
    ring
  have fi:Integrable f:=by
    have hc:=fourier_cont P F J x t r α wt R rc
    refine (hi.const_mul m).mono' (Continuous.aestronglyMeasurable (by
      dsimp only [f]
      simp only [fit_energy]
      fun_prop)) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f ξ by dsimp only [f];rw [fit_energy];positivity)]
    exact hf ξ
  refine ⟨fi,(integral_mono fi (hi.const_mul m) hf).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hv mn
#print axioms fourier_L1
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
