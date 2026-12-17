import ConcreteFaceReservoir
import OrdinaryStandardFitted
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary OrdinaryCLT EmpiricalRankEvents EmpiricalMoments PolynomialBandShift
variable {p:ℕ}[NeZero p]
theorem centered_as_sub {n:ℕ}(x:Rows n p)(i:Fin n):centered x i=x i-fittedMean x:=by
  ext j;dsimp [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring

/-- The retained component for a population quadratic face score. -/
theorem population_face {κ Λ M:ℝ}(kp:0<κ)(mp:0≤M):
    ∃K:ℝ,1≤K ∧ ∀P:RowLaw p,standardRows P→momentBound P 3 M→spectralBounds P κ Λ→
    ∀{h C:ℝ},0<h→0≤C→h*K≤1→∀L:Fin p→Fin p→Fin p→ℝ,(∀j i k,|L j i k|≤C)→
    let D:=h*(sqrt p*((p:ℝ)^2*C*(1+K^2)))
    32*D^2≤κ→1/2≤PopulationCore.keptAmp K P ∧ ∃c:EV p,
      coreProperty ((PopulationCore.coreLaw K P).map (fun x=>toEucl (faceRow P L h x)-c)) (sqrt p*(2*K)+2*D) (κ/8):=by
  obtain ⟨K,k1,base⟩:=PopulationCore.population_covariance_core p (Λ:=Λ) kp mp
  refine ⟨K,k1,?_⟩
  intro P std mom spec h C hp cp hw L coef D drift
  obtain ⟨mass,supp,cent,lower⟩:=base P std mom spec
  refine ⟨mass,?_⟩
  let m:=toEucl (fun j=>PopulationCore.firstMom K P j/PopulationCore.keptAmp K P)
  have ident:∀x:V p,toEucl x=PopulationCore.stdKept K P x+m:=by intro x;ext j;change x j=x j-PopulationCore.firstMom K P j/PopulationCore.keptAmp K P+PopulationCore.firstMom K P j/PopulationCore.keptAmp K P;ring
  exact actual_face_core (PopulationCore.coreLaw K P) P std mom id measurable_id
    (PopulationCore.stdKept K P) (PopulationCore.mstd K P) m hp (by linarith) cp hw
    (PopulationCore.kept_in K P (by linarith)) (ae_of_all _ ident) ⟨supp,cent,lower⟩ L coef drift

/-- Under the actual fitted labels, diagonal normalization preserves the compact
covariance floor. The scatter threshold and the third moment of the fitted
parent may be chosen separately, so the constants of the smoothing reservoir
do not deteriorate with its random third absolute moment. -/
theorem fitted_face {n:ℕ}[NeZero n](x:Rows n p)(d:V p){κ K l r W:ℝ}
    (kp:0<κ)(k0:0≤K)(lp:0<l)(rp:0≤r)(lo:∀j,l≤|d j|)(hi:∀j,|d j|≤r)(avg:‖fittedMean x‖≤W)
    (base:covarianceCore K κ x)(std:standardRows (standardizedFitted x d))
    {h C:ℝ}(hp:0<h)(cp:0≤C)(hw:h*(r*(K+W))≤1)
    (L:Fin p→Fin p→Fin p→ℝ)(coef:∀j i k,|L j i k|≤C):
    let P:=standardizedFitted x d
    let X:=fun i=>units d (centered x i)
    let D:=h*(sqrt p*((p:ℝ)^2*C*(1+(r*(K+W))^2)))
    32*D^2≤κ*l^2→∃c:EV p,
      coreProperty ((coreLaw K x).map (fun i=>toEucl (faceRow P L h (X i))-c))
        (r*(sqrt p*(2*K))+2*D) ((κ*l^2)/8):=by
  intro P X D drift
  let μ:=coreLaw K x
  let Y:=fun i:Fin n=>diag d (stdKept K x i)
  let m:=toEucl (fun j=>d j*(firstMom K x j/keptAmp K x-(fittedMean x) j))
  have ident(i:Fin n):toEucl (X i)=Y i+m:=by
    ext j;change d j*(centered x i) j=d j*(x i j-firstMom K x j/keptAmp K x)+d j*(firstMom K x j/keptAmp K x-(fittedMean x) j)
    rw [centered_as_sub];change d j*(x i j-(fittedMean x) j)=_;ring
  have W0:0≤W:=(norm_nonneg _).trans avg
  have g:=kept_in K x (by linarith only [base.1])
  have raw:∀ᵐ i ∂μ,‖X i‖≤r*(K+W):=by
    filter_upwards [g] with i xi
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2;intro j
    change |d j*(centered x i) j|≤_;rw [abs_mul]
    have c:‖centered x i‖≤K+W:=by rw [centered_as_sub];exact (norm_sub_le ..).trans (add_le_add xi avg)
    exact mul_le_mul (hi j) ((abs_coord (centered x i) j).trans c) (abs_nonneg _) rp
  have eq:μ.map Y=(stdKeptLaw K x).map (diag d):=by
    unfold stdKeptLaw;rw [Measure.map_map (diag_m d) (measurable_of_finite _)];rfl
  have loY:coreProperty (μ.map Y) (r*(sqrt p*(2*K))) ((κ*l^2)/2):=by
    rw [eq,show κ*l^2/2=(κ/2)*l^2 by ring]
    exact core_scaled _ d base.2 (by positivity) lp.le rp lo hi
  exact actual_face_core μ P std (standardFitted_moment x d rp hi) X (measurable_of_finite _)
    Y (measurable_of_finite _) m hp (by positivity) cp hw raw (ae_of_all _ ident) loY L coef drift
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.population_face
#print axioms SelfNormalized.EmpiricalReservoir.fitted_face
