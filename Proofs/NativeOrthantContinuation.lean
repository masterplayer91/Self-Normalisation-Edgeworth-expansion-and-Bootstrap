import CoordinateMixedScore
import HybridNormalization
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped NNReal Classical
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary BootstrapInterpolation Specification
variable {Ω:Type}[MeasurableSpace Ω]

/-- Discharges the C³ continuation used in the ordinary-bootstrap orthant
theorem. Uniform in n and the cutoff event, fixed noise shared across all
interpolation stages. Each assumption concerns a bounded piece of a single
unscaled row distribution. -/
theorem native_orthant_continuation {p:ℕ}[NeZero p](G:ℕ)(pg:p+1<G){β B vmin:ℝ}(bet:0<β)(Bp:0<B)(vp:0<vmin):
    ∃b C H:ℝ,0<b ∧ 0≤C ∧ 0≤H ∧ ∀(P Q:Measure Ω)[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    (X Z:Ω→Vec p)(mx:Measurable X)(mz:Measurable Z),
    ScoreCore P (fun v=>(coordMap p).symm (X v)) β B vmin → ScoreCore Q (fun v=>(coordMap p).symm (Z v)) β B vmin →
    ∀(n:ℕ),1≤n→∀{h:ℝ},0<h→(n:ℝ)*h^2=1→∀(A:Set (Vec p))(am:MeasurableSet A),
    let D:=P.map (fun v=>h • X v)
    let M:=Q.map (fun v=>h • Z v)
    letI:IsProbabilityMeasure D:=isProbabilityMeasure_map (measurable_const.smul mx).aemeasurable
    letI:IsProbabilityMeasure M:=isProbabilityMeasure_map (measurable_const.smul mz).aemeasurable
    let f:=step (coordinateNoise p G (4*Real.pi*h/b)) (indicatorTest A am)
    ∀j,j+1≤n→ ∃S:Test (Vec p),(∀y,|(mixed D M (n-1) j f).value y-S.value y|≤C*h^3) ∧
       ContDiff ℝ 3 S.value ∧ ∀l≤3,∀y,‖iteratedFDeriv ℝ l S.value y‖≤H:=by
  obtain ⟨b,K,bp,k0,data⟩:=mixed_score_core (Ω:=Ω) (p:=p) 3 G pg bet Bp vp
  let V:=(coordMap p).symm
  let C:=max (512/β^2) ((2+8*(G:ℝ)/β)^2)
  let H:=K*(max 1 ‖V.toContinuousLinearMap‖)^3
  have h0:0≤H:=by dsimp [H];positivity
  refine ⟨b,C,H,bp,(by dsimp [C];positivity),h0,?_⟩
  intro P Q _ _ X Z mx mz cx cz n hn h hp scale A am D M f j jn
  letI:IsProbabilityMeasure D:=isProbabilityMeasure_map (measurable_const.smul mx).aemeasurable
  letI:IsProbabilityMeasure M:=isProbabilityMeasure_map (measurable_const.smul mz).aemeasurable
  obtain ⟨h1,large|small⟩:=hybrid_scale hp bet G n hn scale
  · obtain ⟨lo,hi,gn,ex⟩:=large
    have va:=V.continuous.measurable
    have Gt:=data P Q (fun v=>V (X v)) (fun v=>V (Z v)) (va.comp mx) (va.comp mz) cx cz
      (n-1) j (by omega) hp h1 lo hi gn ((coordMap p) ⁻¹' A) ((coordMap p).continuous.measurable am)
    obtain ⟨F,err,sm,der⟩:=Gt
    obtain ⟨S,eqn,smooth,jet⟩:=pull_smooth_test F k0 sm der
    refine ⟨S,?_,smooth,jet⟩
    intro x
    rw [eqn,coordinate_mixed P Q X Z mx mz (n-1) j h (4*Real.pi*h/b) A am x]
    exact (err (V x)).trans (ex.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · let S:Test (Vec p):={value:=fun _=>0,meas:=measurable_const,bounded:=⟨0,by simp⟩}
    refine ⟨S,?_,contDiff_const,?_⟩
    · intro x
      have bounds:=mixed_interval P Q (fun v=>h • X v) (fun v=>h • Z v) (measurable_const.smul mx) (measurable_const.smul mz)
        (n-1) j (coordinateNoise p G (4*Real.pi*h/b)) A am x
      change |(mixed D M (n-1) j f).value x-0|≤_
      rw [sub_zero,abs_of_nonneg bounds.1]
      exact bounds.2.trans (small.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · intro j jr x;by_cases z:j=0
      · subst j;simpa [S,norm_iteratedFDeriv_zero] using h0
      · simpa [S,iteratedFDeriv_const_of_ne z] using h0
end SelfNormalized.OrdinaryCLT
#print axioms SelfNormalized.OrdinaryCLT.native_orthant_continuation
