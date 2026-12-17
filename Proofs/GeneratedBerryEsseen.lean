import PrimitiveBerryEsseen
import ScoreCoreTransport
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary OrdinaryCLT EmpiricalThird ProjectedSandwich ShiftedInversion EmpiricalCalibration BootstrapInterpolation
/-- The bound has *linear* dependence on a possibly data-dependent third
moment. The constant is uniform across all regularized parent score generators,
including finite raw-index generators. No smoothness condition is placed on
the actual row distribution. -/
theorem generated_orthant_berry (p:ℕ)[NeZero p](Ω:Type)[MeasurableSpace Ω]{κ Λ B κ₀:ℝ}
    (kp:0<κ)(bp:0<B)(lp:0<κ₀):
    ∃C:ℝ,0≤C ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(xm:Measurable X)(P:RowLaw p),
      μ.map X=(P:Measure (Vec p))→ScoreCore μ (fun z=>toEucl (X z)) (1/2) B κ₀→
      (∀i,(∫x:Vec p,x i ∂(P:Measure (Vec p)))=0)→∀M:ℝ,0≤M→momentBound P 3 M→spectralBounds P κ Λ→
      ∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→∀n:ℕ,1≤n→∀{h:ℝ},0<h→(n:ℝ)*h^2=1→∀t:Vec p,
      |cdf (sums ((P:Measure (Vec p)).map (fun x=>h • x)) n) t-cdf (factorLaw A) t|≤C*(1+M)*h:=by
  obtain ⟨W,wp1,gau⟩:=gaussian_seed_core p (Λ:=Λ) kp
  let V:=max B (sqrt p*(2*W))
  let vmin:=min κ₀ (κ/2)
  have Vp:0<V:=bp.trans_le (le_max_left _ _)
  have lv:0<vmin:=lt_min lp (by linarith)
  let G:=p+2
  obtain ⟨s,b,H,sp,b0,H0,reg⟩:=native_orthant_continuation (Ω:=Ω×Vec p) G (show p+1<G by dsimp [G];omega)
    (show 0<(1/2:ℝ) by norm_num) Vp lv
  let a:=(G:ℝ)*(4*Real.pi/s)*(∫z:EV p,‖z‖ ∂compactNoise p)
  have ap:0≤a:=by dsimp only [a];exact mul_nonneg (by positivity) (integral_nonneg (fun _=>norm_nonneg _))
  let J:=((p:ℝ)*sqrt Λ)^3*(p*4)
  let w:=2*p*(2*sqrt (Real.pi/(κ/4)))
  let c₀:=2*b+H*J+w*(2*a+sqrt Λ+16*J/κ)
  let c₁:=H*p+w*(16*p/κ)
  have jp:0≤J:=by dsimp only [J];positivity
  have wp:0≤w:=by dsimp only [w];positivity
  have c0p:0≤c₀:=by dsimp only [c₀];positivity
  have c1p:0≤c₁:=by dsimp only [c₁];positivity
  refine ⟨c₀+c₁,add_nonneg c0p c1p,?_⟩
  intro μ _ X xm P gen raw mean M mp mom spec A fac n hn h hp scale t
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let γ:=freq p
  let ν:=μ.prod γ
  let first:=fun v:Ω×Vec p=>X v.1
  let last:=fun v:Ω×Vec p=>A.mulVec v.2
  let σ:=4*Real.pi*h/s
  let N:=coordinateNoise p G σ
  obtain ⟨ni,ne⟩:=coordinate_noise_first p G σ
  have ns:(∫z:Vec p,‖z‖ ∂N)≤a*h:=by apply ne.trans_eq;dsimp only [a,σ];rw [abs_of_pos (by positivity)];ring
  have fst:MeasurePreserving Prod.fst ν μ:=⟨measurable_fst,by simp [ν]⟩
  have snd:MeasurePreserving Prod.snd ν γ:=⟨measurable_snd,by simp [ν]⟩
  have xx:ScoreCore ν (fun v=>toEucl (first v)) (1/2) V vmin:=
    score_pullback μ ν _ fst _ (toEucl_m.comp xm) (score_monotone μ _ raw le_rfl (le_max_left _ _) (min_le_left _ _))
  obtain ⟨mass,c,comp⟩:=gau P spec A fac (fun j=>by rw [fac];exact (spectral_diagonal P spec j).2)
  let T:=A.mulVec ⁻¹'PopulationCore.ballK W
  have gz:ScoreCore γ (fun z=>toEucl (A.mulVec z)) (1/2) V vmin:=⟨T,(factor_m A) (PopulationCore.msBall W),mass,c,core_mono comp (le_max_right _ _) (min_le_right _ _)⟩
  have zz:ScoreCore ν (fun v=>toEucl (last v)) (1/2) V vmin:=score_pullback γ ν _ snd _ (toEucl_m.comp (factor_m A)) gz
  let ds:=fun z:Vec p=>h • z
  let mg:=fun z:Vec p=>h • A.mulVec z
  have dm:Measurable ds:=measurable_const.smul measurable_id
  have gm:Measurable mg:=measurable_const.smul (factor_m A)
  have px: ν.map (fun v=>h • first v)=(P:Measure (Vec p)).map ds:=by
    rw [←gen,Measure.map_map dm xm,←fst.map_eq,Measure.map_map (dm.comp xm) measurable_fst];rfl
  have pz: ν.map (fun v=>h • last v)=γ.map mg:=by rw [←snd.map_eq,Measure.map_map gm measurable_snd];rfl
  have hy:=reg ν ν first last (xm.comp measurable_fst) ((factor_m A).comp measurable_snd) xx zz n hn hp scale (lowerBox t) (lowerBox_meas t)
  simp only [px,pz] at hy
  have bound:=original_orthant_gaussian P A fac mom kp mean (spectral_diagonal P spec) n hn h hp scale N ni b0 H0 ns t hy
  apply bound.trans;apply mul_le_mul_of_nonneg_right _ hp.le
  change 2*b+H*(p*M+J)+w*(2*a+sqrt Λ+16*(p*M+J)/κ)≤_
  have e:2*b+H*(p*M+J)+w*(2*a+sqrt Λ+16*(p*M+J)/κ)=c₀+c₁*M:=by dsimp only [c₀,c₁];ring
  rw [e];nlinarith only [c1p,mul_nonneg c0p mp]

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.generated_orthant_berry
