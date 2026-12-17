import TrueGaussianCore
import MajorityScoreCore
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical Matrix RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary EmpiricalThird PolynomialBandShift ProjectedSandwich ShiftedInversion EmpiricalCalibration
variable {p:ℕ}[NeZero p]

theorem spectral_diagonal (P:RowLaw p){κ Λ:ℝ}(sp:spectralBounds P κ Λ)(i:Fin p):κ≤correl P i i ∧ correl P i i≤Λ:=by
  have z:=sp (Pi.single i 1)
  simpa [Pi.single_apply,ite_mul,mul_ite] using z

theorem core_mono {ν:Measure (EV p)}{B B' κ κ':ℝ}(core:coreProperty ν B κ)(ub:B≤B')(lo:κ'≤κ):
    coreProperty ν B' κ':=⟨core.1.mono fun _ a=>a.trans ub,core.2.1,
      fun u=>(mul_le_mul_of_nonneg_right lo (sq_nonneg _)).trans (core.2.2 _)⟩

/-- Each of the two actual row generators provides the native smoothing
component required by the replacement theorem, uniformly over all parents. -/
theorem primitive_pair_cores (p:ℕ)[NeZero p]{M κ Λ:ℝ}(mp:0≤M)(kp:0<κ):
    ∃B:ℝ,0<B ∧ ∀P:RowLaw p,
      (∀i,(∫x:Vec p,x i ∂(P:Measure (Vec p)))=0)→momentBound P 3 M→spectralBounds P κ Λ→
      ∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→
      letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
      OrdinaryCLT.ScoreCore (P:Measure (Vec p)) toEucl (1/2) B (κ/2) ∧
      OrdinaryCLT.ScoreCore (freq p) (fun z=>toEucl (A.mulVec z)) (1/2) B (κ/2):=by
  obtain ⟨K,kp1,raw⟩:=PopulationCore.centered_covariance_core p (Λ:=Λ) kp mp
  obtain ⟨W,wp1,gau⟩:=gaussian_seed_core p (Λ:=Λ) kp
  let B:=1+max (sqrt p*(2*K)) (sqrt p*(2*W))
  have b0:0<B:=by dsimp only [B];linarith only [le_max_left (sqrt p*(2*K)) (sqrt p*(2*W)),mul_nonneg (sqrt_nonneg (p:ℝ)) (show 0≤2*K by linarith)]
  refine ⟨B,b0,?_⟩
  intro P mean mom spec A fac
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  constructor
  · obtain ⟨mas,supp,cent,low⟩:=raw P mean mom spec
    let c:=toEucl (fun j=>PopulationCore.firstMom K P j/PopulationCore.keptAmp K P)
    refine ⟨PopulationCore.ballK K,PopulationCore.msBall K,mas,c,?_⟩
    change coreProperty (PopulationCore.stdKeptLaw K P) B (κ/2)
    exact core_mono ⟨supp,cent,low⟩ (by dsimp only [B];linarith only [le_max_left (sqrt p*(2*K)) (sqrt p*(2*W))]) (le_refl _)
  · let S:=A.mulVec ⁻¹'PopulationCore.ballK W
    obtain ⟨mas,c,q⟩:=gau P spec A fac (fun i=>by rw [fac];exact (spectral_diagonal P spec i).2)
    refine ⟨S,(factor_m A) (PopulationCore.msBall W),mas,c,?_⟩
    exact core_mono q (by dsimp only [B];linarith only [le_max_right (sqrt p*(2*K)) (sqrt p*(2*W))]) (le_refl _)
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.primitive_pair_cores
