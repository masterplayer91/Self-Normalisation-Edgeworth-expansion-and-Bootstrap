import UniformRescaling
import OrdinaryEmpiricalEndpoint
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalOrdinary EmpiricalRankEvents

def popSD {p:ℕ}(P:RowLaw p)(i:Fin p):ℝ:=sqrt (correl P i i)
def standardizedLaw {p:ℕ}(P:RowLaw p):RowLaw p:=scaleLaw (fun i=>(popSD P i)⁻¹) P
def popCorrelation {p:ℕ}(P:RowLaw p)(i j:Fin p):ℝ:=correl P i j/(popSD P i*popSD P j)

def scaledMoment {p:ℕ}(P:RowLaw p)(q M:ℝ):Prop:=
  ∀i,Integrable (fun x:Vec p=>|x i/popSD P i|^q) (P:Measure (Vec p)) ∧
    (∫x:Vec p,|x i/popSD P i|^q ∂(P:Measure (Vec p)))≤M
def correlationInterval {p:ℕ}(P:RowLaw p)(κ K:ℝ):Prop:=
  ∀v:Vec p,κ*(∑i,v i^2)≤∑i,∑j,v i*popCorrelation P i j*v j ∧
       (∑i,∑j,v i*popCorrelation P i j*v j)≤K*(∑i,v i^2)

theorem standardization_class {p:ℕ}(P:RowLaw p)
    (zero:∀i,∫x:Vec p,x i ∂(P:Measure (Vec p))=0)(pos:∀i,0<correl P i i):
    let Q:=standardizedLaw P
    standardRows Q ∧ correl Q=popCorrelation P ∧
    (∀q M:ℝ,momentBound Q q M ↔ scaledMoment P q M) ∧
    (∀κ K:ℝ,spectralBounds Q κ K ↔ correlationInterval P κ K):=by
  intro Q
  let d:=fun i=>(popSD P i)⁻¹
  have corr(i j):correl Q i j=d i*d j*correl P i j:=by
    change (∫x:Vec p,x i*x j ∂(P:Measure (Vec p)).map (units d))=_
    rw [integral_map (units_measurable d).aemeasurable ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    calc (∫x:Vec p,units d x i*units d x j ∂(P:Measure (Vec p)))=∫x:Vec p,(d i*d j)*(x i*x j) ∂(P:Measure (Vec p)):=by
           apply integral_congr_ae;exact ae_of_all _ fun z=>by dsimp only [units];ring
         _=_:=integral_const_mul ..
  have mat:correl Q=popCorrelation P:=by
    ext i j;rw [corr];dsimp only [d,popCorrelation];rw [div_eq_mul_inv,mul_inv];ring
  refine ⟨?_,mat,?_,?_⟩
  · intro i
    constructor
    · change (∫x:Vec p,x i ∂(P:Measure (Vec p)).map (units d))=0
      rw [integral_map (units_measurable d).aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
      change (∫x:Vec p,d i*x i ∂(P:Measure (Vec p)))=0;rw [integral_const_mul,zero,mul_zero]
    · rw [corr]
      dsimp only [d,popSD];field_simp [(sqrt_pos.mpr (pos i)).ne'];nlinarith only [sq_sqrt (pos i).le]
  · intro q M
    apply forall_congr';intro i
    let f:=fun x:Vec p=>|x i|^q
    have fm:Measurable f:=(measurable_pi_apply i).abs.pow_const q
    change (Integrable f ((P:Measure (Vec p)).map (units d)) ∧ (∫x,f x ∂(P:Measure (Vec p)).map (units d))≤M) ↔ _
    rw [integrable_map_measure fm.aestronglyMeasurable (units_measurable d).aemeasurable,
      integral_map (units_measurable d).aemeasurable fm.aestronglyMeasurable]
    simp only [Function.comp_def,f,units,d,div_eq_inv_mul]
  · intro κ K;unfold spectralBounds correlationInterval;rw [mat]

/-- Every original centered law with positive finite variances is covered with
the very same constant as its standardized law. Correlation and the moments
of X_j/sigma_j are explicit in the assumptions. -/
theorem fixed_rate_general_variance (p:ℕ)[NeZero p](j:Method){q order η M κ K b ρ:ℝ}{d:ℕ}
    (ep:0<η)(eu:η≤1/2)(rate:FixedEmpiricalRate p (fun _ _=>rule j η) q order η M κ K b ρ d):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),
    (∀i,∫x:Vec p,x i ∂(P:Measure (Vec p))=0)→(∀i,0<correl P i i)→
    scaledMoment P q M→correlationInterval P κ K→liftGap (standardizedLaw P) d b ρ→
    uniformError P (rule (n:=n) j η) η≤C/(n:ℝ)^order:=by
  obtain ⟨C,cp,run⟩:=rate
  refine ⟨C,cp,?_⟩
  intro n _ P mean pos mom spec gap
  obtain ⟨st,mat,mt,sp⟩:=standardization_class P mean pos
  rw [←uniform_error_scale P (fun i=>(popSD P i)⁻¹) (fun i=>inv_pos.mpr (sqrt_pos.mpr (pos i))) j ep eu]
  exact run n (standardizedLaw P) st ((mt q M).mpr mom) ((sp κ K).mpr spec) gap

theorem third_general_variance (p:ℕ)[NeZero p]{η M κ K:ℝ}
    (ep:0<η)(eu:η≤1/2)(M0:0≤M)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),
    (∀i,∫x:Vec p,x i ∂(P:Measure (Vec p))=0)→(∀i,0<correl P i i)→
    scaledMoment P 3 M→correlationInterval P κ K→
    uniformError P (empiricalSingle (n:=n) .upper) η≤C/sqrt (n:ℝ):=by
  obtain ⟨C,cp,run⟩:=OrdinaryCLT.ordinary_empirical_third_moment p ep eu M0 kp Kp
  refine ⟨C,cp,?_⟩
  intro n _ P mean pos mom spec
  obtain ⟨st,mat,mt,sp⟩:=standardization_class P mean pos
  change uniformError P (rule (n:=n) .directUpper η) η≤_
  rw [←uniform_error_scale P (fun i=>(popSD P i)⁻¹) (fun i=>inv_pos.mpr (sqrt_pos.mpr (pos i))) .directUpper ep eu]
  exact run n (standardizedLaw P) st ((mt 3 M).mpr mom) ((sp κ K).mpr spec)

end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.third_general_variance
#print axioms SelfNormalized.EmpiricalEndpoint.fixed_rate_general_variance
