import StandardizedAnyWindow
import FourthFitLinear
import FittedCubeTrial
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalFrequency EmpiricalTube EmpiricalMoments EmpiricalTwoBands TrueBoundedComponent EmpiricalCube OrdinaryCLT EmpiricalOrdinary EmpiricalRankEvents
theorem standardFitted_fourth {n p:ℕ}[NeZero n](x:Rows n p)(d:Vec p){B:ℝ}
    (Bp:0≤B)(upper:∀i,|d i|≤B):
    momentBound (standardizedFitted x d) 4 (16*B^4*((n:ℝ)⁻¹*∑i,‖x i‖^4)):=by
  let law:=(standardizedFitted x d:Measure (Vec p))
  let pwr(j:Fin p)(y:Vec p):=|y j|^4
  have me(j):Measurable (pwr j):=by dsimp [pwr];fun_prop
  have ident(k:Fin n):centered x k=x k-fittedMean x:=by
    ext j;dsimp [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
  intro j
  have eqr(y:Vec p):|y j|^(4:ℝ)=pwr j y:=Real.rpow_natCast _ 4
  simp_rw [eqr]
  constructor
  · change Integrable (pwr j) ((indexLaw n).map (fun k=>units d (centered x k)))
    apply (integrable_map_measure (me j).aestronglyMeasurable (measurable_of_finite _).aemeasurable).2
    exact Integrable.of_finite
  · rw [standardizedFitted_int x d (pwr j) (me j)]
    have ri(k:Fin n):pwr j (units d (centered x k))≤B^4*‖x k-fittedMean x‖^4:=by
      dsimp only [pwr,units];rw [abs_mul,mul_pow,ident]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (upper j) 4)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_coord _ _) 4) (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _=>ri k)) (by positivity:(0:ℝ)≤(n:ℝ)⁻¹)).trans
    rw [←Finset.mul_sum,show (n:ℝ)⁻¹*(B^4*∑ k,‖x k-fittedMean x‖^4)=B^4*empiricalMoment 4 x by dsimp [empiricalMoment];ring]
    have be:=empiricalMoment_le (NeZero.pos n) 4 x;norm_num at be
    exact (mul_le_mul_of_nonneg_left be (pow_nonneg Bp 4)).trans_eq (by ring)

def rowFourth {n p:ℕ}(x:Rows n p):ℝ:=256*((n:ℝ)⁻¹*∑i,‖x i‖^4)

def localBand {p k d:ℕ}(F:Frame p k d)(P:RowLaw p)(b R ρ:ℝ):Prop:=
  ∀t∈band b R,‖∫z,phase F t z ∂(P:Measure (Vec p))‖≤ρ

/-- An actual centered and standardized empirical law. The fourth-moment
price is a sample average, while the frequency and spectral constants are
independent of that price. -/
structure LevelFit {p k d n:ℕ}[NeZero n](F:Frame p k d)(x:Rows n p)(κ Λ c R u:ℝ):Prop where
  avg:‖fittedMean x‖≤1
  diag:∀j,1/4 ≤ inSample x j j
  scale:∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2
  spectral:spectralBounds (standardizedFitted x (varianceScale x)) κ Λ
  row:∀i,(sqrt (n:ℝ))⁻¹*‖x i‖≤1
  standard:standardRows (standardizedFitted x (varianceScale x))
  moment:momentBound (standardizedFitted x (varianceScale x)) 4 (rowFourth x)
  window:localBand F (standardizedFitted x (varianceScale x)) c R u

theorem one_empirical_level {p k d:ℕ}[NeZero p](F:Frame p k d){κ Λ b ρ:ℝ}
    (kp:0<κ)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃c u:ℝ,0<c ∧ 0≤u ∧ u<1 ∧ ∀A:ℝ,0<A→∃G D:ℝ,0<G ∧ 0<D ∧
    ∀{M:ℝ},0≤M→∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 4 M→spectralBounds P κ Λ→
    localBand F P b (G*maxFreq n p) ρ→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D*(1+p*M)/n ∧
      ∀x:Rows n p,x∉Z→LevelFit F x (κ/2) (Λ+κ/2) c (A*maxFreq n p) u:=by
  obtain ⟨S,sp,raw⟩:=fit_four_linear (p:=p) (Λ:=Λ) kp
  obtain ⟨c,u,cp,u0,ul,inherit⟩:=standardized_fitted_window F bp r0 r1
  refine ⟨c,u,cp,u0,ul,?_⟩
  intro A ap
  obtain ⟨G,H,gp,hp,win⟩:=inherit A ap
  refine ⟨G,S+H,gp,add_pos sp hp,?_⟩
  intro M mp n _ P std mom spec gap
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  obtain ⟨E,ee,gr⟩:=raw mp n P std mom spec
  obtain ⟨Z,ze,gw⟩:=win n P std gap
  refine ⟨E∪Z,(measureReal_union_le ..).trans ((add_le_add ee ze).trans ?_),?_⟩
  · rw [←add_div];apply div_le_div_of_nonneg_right _ np.le
    nlinarith only [mul_nonneg hp.le (mul_nonneg (Nat.cast_nonneg p:0≤(p:ℝ)) mp)]
  intro x hx
  obtain ⟨av,dg,sc,ss,rr⟩:=gr x (fun t=>hx (Or.inl t))
  have v:=gw x (fun t=>hx (Or.inr t)) av sc
  refine ⟨av,dg,sc,ss,rr,standardizedFitted_std x (fun j=>lt_of_lt_of_le (by norm_num) (dg j)),?_,?_⟩
  · have m4:=standardFitted_fourth x (varianceScale x) (B:=2) (by norm_num) (fun j=>by rw [abs_of_nonneg (by linarith [(sc j).1])];exact (sc j).2)
    norm_num [rowFourth] at m4 ⊢
    exact m4
  · intro t ht
    change ‖∫z,phase F t z ∂(indexLaw n).map (cubeRows x)‖≤u
    rw [integral_map (measurable_of_finite _).aemeasurable (phase_meas F t).aestronglyMeasurable]
    exact v t ht

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.one_empirical_level
