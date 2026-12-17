import GaussianRowAggregation
import GaussianRowMoment
open MeasureTheory Set Finset Real
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification EmpiricalCalibration BootstrapInterpolation ShiftedInversion ProjectedSandwich

/-- Orthant transfer for the true row law and its actual covariance-matched
Gaussian, on the original probability space. The smooth continuation
hypothesis concerns a leave-one-row-out hybrid of the two scaled row laws. -/
theorem original_orthant_gaussian {p:ℕ} [NeZero p] (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ) (fac:A*A.transpose=correl P)
    {M κ K:ℝ}(moment:momentBound P 3 M)(kp:0<κ)
    (mean:∀i,(∫z:Vec p,z i ∂(P:Measure (Vec p)))=0)
    (var:∀i,κ≤correl P i i ∧ correl P i i≤K)
    (n:ℕ)(hn:1≤n)(h:ℝ)(hp:0<h)(scale:(n:ℝ)*h^2=1)
    (N:Measure (Vec p))[IsProbabilityMeasure N](ni:Integrable (fun z:Vec p=>‖z‖) N)
    {a b H:ℝ}(hb:0≤b)(hH:0≤H)(ns:(∫z:Vec p,‖z‖ ∂N)≤a*h)(t:Vec p)
    (reg:let D:=(P:Measure (Vec p)).map (fun z=>h • z)
         let G:=(freq p).map (fun z=>h • A.mulVec z)
         letI : IsProbabilityMeasure D:=isProbabilityMeasure_map (measurable_id.const_smul h).aemeasurable
         letI : IsProbabilityMeasure G:=isProbabilityMeasure_map ((show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop).const_smul h).aemeasurable
         let f:=step N (indicatorTest (lowerBox t) (lowerBox_meas t))
         ∀j,j+1≤n→∃S:Test (Vec p),(∀y,|(mixed D G (n-1) j f).value y-S.value y|≤b*h^3) ∧
            ContDiff ℝ 3 S.value ∧ ∀l≤3,∀y,‖iteratedFDeriv ℝ l S.value y‖≤H):
    let J:=(p:ℝ)*M+((p:ℝ)*sqrt K)^3*(p*4)
    |cdf (sums ((P:Measure (Vec p)).map (fun z=>h • z)) n) t-cdf (factorLaw A) t|≤
      (2*b+H*J+2*p*(2*sqrt (Real.pi/(κ/4)))*(2*a+sqrt K+16*J/κ))*h :=by
  intro J
  let μ:Measure (Vec p):=P
  let γ:=freq p
  let joint:=μ.prod γ
  let Z:=fun z:Vec p×Vec p=>A.mulVec z.2
  let D:=μ.map (fun z=>h • z)
  let G:=γ.map (fun z=>h • A.mulVec z)
  haveI:IsProbabilityMeasure μ:=P.2
  haveI:IsProbabilityMeasure γ:=inferInstanceAs (IsProbabilityMeasure (freq p))
  have mA:Measurable A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  have md:Measurable (fun z:Vec p=>h • z):=measurable_id.const_smul h
  have mg:Measurable (fun z:Vec p=>h • A.mulVec z):=mA.const_smul h
  haveI:IsProbabilityMeasure D:=isProbabilityMeasure_map md.aemeasurable
  haveI:IsProbabilityMeasure G:=isProbabilityMeasure_map mg.aemeasurable
  have fst:MeasurePreserving Prod.fst joint μ:=⟨measurable_fst,by simp [joint]⟩
  have snd:MeasurePreserving Prod.snd joint γ:=⟨measurable_snd,by simp [joint]⟩
  have mp:joint.map (fun z:Vec p×Vec p=>h • z.1)=D:=by
    rw [show D=(joint.map Prod.fst).map (fun z:Vec p=>h • z) by rw [fst.map_eq],Measure.map_map md measurable_fst];rfl
  have mz:joint.map (fun z:Vec p×Vec p=>h • Z z)=G:=by
    rw [show G=(joint.map Prod.snd).map (fun z:Vec p=>h • A.mulVec z) by rw [snd.map_eq],Measure.map_map mg measurable_snd];rfl
  have ga (i) (z:Vec p):A.mulVec z i=gaussLin (A i) z:=by simp [Matrix.mulVec,dotProduct,gaussLin,Occupancy.aff]
  have pop:=EmpiricalOrdinary.sup_third P moment
  have gau:=gaussian_third_uniform A (fun i=>by rw [fac];exact (var i).2)
  have fx:Integrable (fun z:Vec p×Vec p=>‖z.1‖^3) joint :=(fst.integrable_comp (measurable_id.norm.pow_const (3:ℕ)).aestronglyMeasurable).2 pop.1
  have fz:Integrable (fun z:Vec p×Vec p=>‖Z z‖^3) joint :=(snd.integrable_comp (mA.norm.pow_const (3:ℕ)).aestronglyMeasurable).2 gau.1
  have bound:=orthant_from_smoothed_hybrids joint Prod.fst Z measurable_fst (mA.comp measurable_snd)
    fx fz (fun i=>by change (∫z:Vec p×Vec p,z.1 i ∂μ.prod γ)=_;rw [integral_fun_fst (fun z:Vec p=>z i)];simpa using mean i)
    (fun i=>by change (∫z:Vec p×Vec p,A.mulVec z.2 i ∂μ.prod γ)=_;simp_rw [ga];rw [integral_fun_snd (gaussLin (A i))];simpa using (gaussian_linear_moments (A i) (A i)).2.2.1)
    (fun i j=>by change (∫z:Vec p×Vec p,z.1 i*z.1 j ∂μ.prod γ)=∫z:Vec p×Vec p,A.mulVec z.2 i*A.mulVec z.2 j ∂μ.prod γ
                 simp_rw [ga];rw [integral_fun_fst (fun z:Vec p=>z i*z j),integral_fun_snd (fun z:Vec p=>gaussLin (A i) z*gaussLin (A j) z)];simp only [measureReal_univ_eq_one,one_smul]
                 exact (show correl P i j=(∑k,A i k*A j k) from (congrFun (congrFun fac i) j).symm).trans (gaussian_linear_moments (A i) (A j)).2.2.2.symm)
    kp (fun i=>by change κ≤(∫z:Vec p×Vec p,z.1 i^2 ∂μ.prod γ) ∧ (∫z:Vec p×Vec p,z.1 i^2 ∂μ.prod γ)≤K;rw [integral_fun_fst (fun z:Vec p=>z i^2)];simpa [correl,μ,pow_two] using var i)
    h hp n hn scale D G N mp mz ni ns hb hH t reg
  let total:=(∫z:Vec p×Vec p,‖z.1‖^3 ∂joint)+(∫z:Vec p×Vec p,‖Z z‖^3 ∂joint)
  have tj:total≤J:=by
    change (∫z:Vec p×Vec p,‖z.1‖^3 ∂μ.prod γ)+(∫z:Vec p×Vec p,‖A.mulVec z.2‖^3 ∂μ.prod γ)≤_
    rw [integral_fun_fst (fun z:Vec p=>‖z‖^3),integral_fun_snd (fun z:Vec p=>‖A.mulVec z‖^3)];simpa using add_le_add pop.2 gau.2
  change |cdf (sums D n) t-cdf (sums G n) t|≤(2*b+H*total+2*p*(2*sqrt (Real.pi/(κ/4)))*(2*a+sqrt K+16*total/κ))*h at bound
  rw [show sums G n=factorLaw A from gaussian_sums_exact A n h scale] at bound
  apply bound.trans
  gcongr
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.original_orthant_gaussian
