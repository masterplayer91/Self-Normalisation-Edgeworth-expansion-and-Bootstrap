import SelfNormalized.Section822RankCube

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}


def cubeBlock (P:ProbabilityMeasure (Vec p)) (J:Finset (Fin p)) (x:Rows n p):=
  ∑a,∑b,∑c,cubeEntry P x (coreIndex J a) (coreIndex J b) (coreIndex J c)

def cubeBill (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) (x:Rows n p):=
  ∑J:Finset (Fin p),weight A s (exp 7) J*(1+J.card)^3*cubeBlock P J x

theorem cube_total [NeZero p] {P:ProbabilityMeasure (Vec p)} {η:ℝ}
    (data:dataClass P M κ U) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω)
    {x:Ω→Rows n p} {R:ℝ} (rn:0≤R)
    (g:∀i j l,Charge μ (fun u=>cubeEntry P (x u) i j l) R):
    Charge μ (fun u=>cubeBill P A s (x u)) (sumBudget U η (exp 7)*R):=by
  let W:=weight A s (exp 7)
  let F:=fun (J:Finset (Fin p)) (u:Ω)=>W J*(1+J.card)^3*cubeBlock P J (x u)
  have w(J):0≤W J:=weight_nn (exp_nonneg 7) A s J
  have z(J:Finset (Fin p)):Charge μ (F J) (W J*(1+J.card)^3*(J.card*(J.card*(J.card*R)))):=by
    let h:=coreIndex J
    let e:=fun i j l u=>cubeEntry P (x u) (h i) (h j) (h l)
    have a(i j):Charge μ (fun u=>∑l,e i j l u) (J.card*R):=
      sum_charge (f:=fun l=>e i j l) (fun l=>g (h i) (h j) (h l))
    have b(i):Charge μ (fun u=>∑j,∑l,e i j l u) (J.card*(J.card*R)):=
      sum_charge (f:=fun j u=>∑l,e i j l u) (a i)
    exact (sum_charge (f:=fun i u=>∑j,∑l,e i j l u) b).mul
      (mul_nonneg (w J) (by positivity))
  change Charge μ (fun u=>∑J,F J u) _
  refine ⟨Finset.measurable_sum _ (fun J _=>(z J).meas),fun u=>sum_nonneg
    (fun J _=>(z J).nn _),integrable_finset_sum _ (fun J _=>(z J).int),?_⟩
  rw [integral_finset_sum _ (fun J _=>(z J).int)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_bound data fac up ep
    (exp_nonneg 7) cent) rn)
  rw [sum_mul]
  apply sum_le_sum;intro J _
  have l:(1+(J.card:ℝ))^3*(J.card:ℝ)^3≤(1+(J.card:ℝ))^9:=by
    have u:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) J.card)
      (le_add_of_nonneg_left zero_le_one) 3
    apply le_trans (mul_le_mul_of_nonneg_left u (by positivity))
    rw [←pow_add];exact pow_le_pow_right₀ (by simp) (by decide)
  apply (z J).est.trans
  have f:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (w J)) rn
  exact le_trans (le_of_eq (by ring)) f



def cubePart (A:Matrix (Fin p) (Fin p) ℝ) (r:ℝ) (J:Finset (Fin p)):=
  weight A r (exp 7) J*(1+J.card)^3*((J.card:ℝ)^3)
theorem cube_part_bound [NeZero p]
    (data:dataClass P M κ U) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)):
    ∑J,cubePart A r J≤sumBudget U η (exp 7):=by
  refine le_trans (sum_le_sum ?_) (weight_bound data fac up ep (exp_nonneg 7) cent)
  intro J _
  rw [cubePart,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_nn (exp_nonneg _) ..)
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) 3)
    (by positivity)).trans ?_
  rw [←pow_add];exact pow_le_pow_right₀ (by simp) (by decide)

end OrdinaryWildThreeHalves.EvenFit.One
