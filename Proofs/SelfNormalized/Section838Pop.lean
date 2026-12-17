import SelfNormalized.Section838Norm
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
open EvenFit.One.Trilinear (Cubic monomial)
def mom3 (P:ProbabilityMeasure (Vec p)) (i j k:Fin p):=
  ∫ v,v i*v j*v k ∂(P:Measure (Vec p))

theorem mom3_le (law:dataClass P M κ U) (i j k:Fin p):
    |mom3 P i j k|≤1+2*M:=by
  let μ:Measure (Vec p):=P
  have sq:Integrable (fun v=>v i^2) μ:=by
    by_contra hn
    have a:=(law.1 i).2.1
    rw [integral_undef hn] at a
    norm_num at a
  have t:=cubic_integrable law (monomial i j k)
  have m:=integral_mono t.abs (sq.add ((law.1 j).2.2.1.add (law.1 k).2.2.1))
    (fun v=>by simpa only [one_mul,one_pow] using product_cost (v i) (v j) (v k) 1)
  erw [integral_add sq ((law.1 j).2.2.1.add (law.1 k).2.2.1),
    integral_add (law.1 j).2.2.1 (law.1 k).2.2.1] at m
  refine abs_integral_le_integral_abs.trans (m.trans ?_)
  unfold μ
  linarith only [(law.1 i).2.1,(law.1 j).2.2.2,(law.1 k).2.2.2]

def rc (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (s:ℝ) := EvenFit.One.Trilinear.coeff (rowFunction n P F s)
def rg (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (s:ℝ) (i j:Fin p) := gramResponse n P F s (basisTable i j)

theorem pop_repr (law:dataClass P M κ U) (n:ℕ) (F:Matrix (Fin p) (Fin p) ℝ) (s β:ℝ):
    (∫ v,popShift n P F s β v ∂(P:Measure (Vec p))) =
    ∑i,∑j,∑k,(rc n P F s i j k + linearArray n P F s β k * rg n P F s i j)*mom3 P i j k:=by
  let a:=fun i j k=>rc n P F s i j k + linearArray n P F s β k * rg n P F s i j
  let g:=fun i j k (v:Vec p)=>a i j k*(v i*v j*v k)
  have eq (v:Vec p):popShift n P F s β v=∑i,∑j,∑k,g i j k v:=by
    unfold popShift
    rw [row_cubic n P F s v,linear_expand,gram_contract]
    simp only [g,a,rc,rg,add_mul,sum_add_distrib]
    congr 1
    simp only [mul_sum,sum_mul]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro k _
    ring
  have x (i j k):Integrable (g i j k) (P:Measure (Vec p)):=
    (cubic_integrable law (monomial i j k)).const_mul _
  have y (i j): Integrable (fun v=>∑k,g i j k v) (P:Measure (Vec p)):=
    integrable_finset_sum _ (fun k _=>x i j k)
  have z (i): Integrable (fun v=>∑j,∑k,g i j k v) (P:Measure (Vec p)):=
    integrable_finset_sum _ (fun j _=>y i j)
  rw [funext eq,integral_finset_sum _ (fun i _=>z i)]
  apply sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun j _=>y i j)]
  apply sum_congr rfl;intro j _
  rw [integral_finset_sum _ (fun k _=>x i j k)]
  apply sum_congr rfl;intro k _
  unfold g
  rw [integral_const_mul]
  rfl
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
