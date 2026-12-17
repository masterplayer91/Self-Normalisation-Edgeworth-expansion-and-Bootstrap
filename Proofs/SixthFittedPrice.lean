import PrepivotQuarticWindows
import FourthFitLinear
import FittedCubeTrial
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalFrequency EmpiricalTube EmpiricalMoments EmpiricalTwoBands TrueBoundedComponent EmpiricalCube OrdinaryCLT EmpiricalEndpoint EmpiricalOrdinary EmpiricalRankEvents
theorem standardFitted_sixth {n p:ℕ}[NeZero n](x:Rows n p)(d:Vec p){B:ℝ}
    (Bp:0≤B)(upper:∀i,|d i|≤B):
    momentBound (standardizedFitted x d) 6 (64*B^6*((n:ℝ)⁻¹*∑i,‖x i‖^6)):=by
  let law:=(standardizedFitted x d:Measure (Vec p))
  let pwr(j:Fin p)(y:Vec p):=|y j|^6
  have me(j):Measurable (pwr j):=by dsimp [pwr];fun_prop
  have ident(k:Fin n):centered x k=x k-fittedMean x:=by
    ext j;dsimp [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
  intro j
  have eqr(y:Vec p):|y j|^(6:ℝ)=pwr j y:=Real.rpow_natCast _ 6
  simp_rw [eqr]
  constructor
  · change Integrable (pwr j) ((indexLaw n).map (fun k=>units d (centered x k)))
    apply (integrable_map_measure (me j).aestronglyMeasurable (measurable_of_finite _).aemeasurable).2
    exact Integrable.of_finite
  · rw [standardizedFitted_int x d (pwr j) (me j)]
    have ri(k:Fin n):pwr j (units d (centered x k))≤B^6*‖x k-fittedMean x‖^6:=by
      dsimp only [pwr,units];rw [abs_mul,mul_pow,ident]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (upper j) 6)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_coord _ _) 6) (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _=>ri k)) (by positivity:(0:ℝ)≤(n:ℝ)⁻¹)).trans
    rw [←Finset.mul_sum,show (n:ℝ)⁻¹*(B^6*∑ k,‖x k-fittedMean x‖^6)=B^6*empiricalMoment 6 x by dsimp [empiricalMoment];ring]
    have be:=empiricalMoment_le (NeZero.pos n) 6 x;norm_num at be
    exact (mul_le_mul_of_nonneg_left be (pow_nonneg Bp 6)).trans_eq (by ring)

def rowSixth {n p:ℕ}(x:Rows n p):ℝ:=4096*((n:ℝ)⁻¹*∑i,‖x i‖^6)


theorem rowSixth_integral {p n:ℕ}[NeZero p][NeZero n](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    Integrable (rowSixth (n:=n) (p:=p)) μ ∧ (∫x,rowSixth x ∂μ)≤4096*p*M:=by
  intro μ
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  obtain ⟨ii,ib⟩:=norm_moment P (by norm_num:0≤(6:ℝ)) mom
  simp only [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast] at ii ib
  have f:Measurable (fun u:Vec p=>‖u‖^6):=by fun_prop
  have ct(i:Fin n):Integrable (fun z:Rows n p=>‖z i‖^6) μ:=
    ((projection_preserves (P:Measure (Vec p)) i).integrable_comp f.aestronglyMeasurable).2 ii
  have ie(i:Fin n):(∫z:Rows n p,‖z i‖^6 ∂μ)=(∫u:Vec p,‖u‖^6 ∂(P:Measure (Vec p))):=by
    have q:=(integral_map (μ:=μ) (measurable_pi_apply i).aemeasurable (f.aestronglyMeasurable (μ:=μ.map (fun x=>x i))))
    rw [(projection_preserves (P:Measure (Vec p)) i).map_eq] at q
    exact q.symm
  refine ⟨((integrable_finset_sum _ (fun i _=>ct i)).const_mul _).const_mul _,?_⟩
  unfold rowSixth
  rw [integral_const_mul,integral_const_mul,integral_finset_sum _ (fun i _=>ct i)]
  simp only [ie,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ np.ne',one_mul]
  nlinarith only [ib]

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.standardFitted_sixth
#print axioms SelfNormalized.EmpiricalReservoir.rowSixth_integral
