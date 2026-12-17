import SelfNormalized.Section818LinearVector
import SelfNormalized.Section818LinearTail
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)

def gramScore (H:Table p) (P:ProbabilityMeasure (Vec p)) (y:Vec p):=
  contraction H (outer y-pop id P)

theorem centered_score {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (H:Table p):
    Integrable (gramScore H P) (P:Measure (Vec p)) ∧
    (∫y,gramScore H P y ∂(P:Measure (Vec p)))=0:=by
  let f:=fun (i j:Fin p) (y:Vec p)=>H i j*(y i*y j-pop id P i j)
  have fi (i j):Integrable (f i j) (P:Measure (Vec p)):=
    (((cross_int data i j).1).sub (integrable_const (pop id P i j))).const_mul _
  have zi (i j):(∫ y,f i j y ∂(P:Measure (Vec p)))=0:=by
    unfold f
    rw [integral_const_mul,integral_sub (cross_int data i j).1 (integrable_const _),
      integral_const,measureReal_univ_eq_one,one_smul]
    simp [pop]
  have ai (i):Integrable (fun y=>∑j,f i j y) (P:Measure (Vec p)):=
    integrable_finset_sum _ (fun j _=>fi i j)
  refine ⟨integrable_finset_sum (univ:Finset (Fin p)) (fun i _=>ai i),?_⟩
  change (∫y,∑i,∑j,f i j y ∂(P:Measure (Vec p)))=0
  rw [integral_finset_sum _ (fun i _=>ai i)]
  apply sum_eq_zero;intro i _
  rw [integral_finset_sum _ (fun j _=>fi i j)]
  simp [zi]

/-- The response table and scalar truncation error depend only on the fixed
mask, level, law, factor and sample size. The representation holds for every
array producing this mask, without conditioning the centering identity on
the selected mask. -/
theorem masked_response [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {η t:ℝ} (up:0<U) (ep:0<η) (ru:rate n p≤1) (ht:0≤t)
    (central:curve A t∈Icc η (1-η)) (S:Finset (Fin p)):
    ∃e:ℝ, |e|≤rate n p^2 * sumBudget U η (exp 1) ∧
      ∀(b:ℝ) (x:Rows n p),keepColumns b x=S →
        affineCDF P A b x t-maskedLaw A S t=
          contraction (priceTable n P A S t) (gramDiff P x)+e:=by
  have rp:0<rate n p:=by
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have en:=zero_lt_one.trans_le (logSize_ge_one n p)
    rw [rate_sqrt_form];positivity
  refine ⟨affinePartial (intersection (gaussMask A S t)) (truncOrder (rate n p))-
    maskedLaw A S t,?_,?_⟩
  · rw [abs_sub_comm]
    exact masked_price data A fac up ep rp ru ht central S
  · intro b x mask
    rw [affine_eq data A fac x b ht,mask,apply_table,priceTable]
    ring

theorem masked_rowwise [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {η t:ℝ} (up:0<U) (ep:0<η) (ru:rate n p≤1) (ht:0≤t)
    (central:curve A t∈Icc η (1-η)) (S:Finset (Fin p)):
    ∃(H:Table p) (e:ℝ), |e|≤rate n p^2 * sumBudget U η (exp 1) ∧
      Integrable (gramScore H P) (P:Measure (Vec p)) ∧
      (∫y,gramScore H P y ∂(P:Measure (Vec p)))=0 ∧
      ∀(b:ℝ) (x:Rows n p),keepColumns b x=S →
        affineCDF P A b x t-maskedLaw A S t=
          (∑i,gramScore H P (x i))/(n:ℝ)+e:=by
  obtain ⟨e,eb,lin⟩:=masked_response data A fac up ep ru ht central S
  let H:=priceTable n P A S t
  exact ⟨H,e,eb,(centered_score data H).1,(centered_score data H).2,
    fun b x hx=>(lin b x hx).trans (congrArg (·+e) (apply_rowwise H P x))⟩

end OrdinaryWildThreeHalves.EvenFit
end
