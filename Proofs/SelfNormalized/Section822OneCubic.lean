import SelfNormalized.Section822OneGap

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

namespace Trilinear


def weightedMoment (x:Rows n p) (w:Vec n) (j l r:Fin p):=∑i,c3 x j l r i*w i^3

def centeringError (z:Rows n p × Vec n) (j l r:Fin p):=
  |(∑i,c3 (resample z.1 z.2) j l r i)-weightedMoment z.1 z.2 j l r|

theorem centering_path [NeZero n] (x:Rows n p) (w:Vec n) (j l r:Fin p):
    centeringError (x,w) j l r≤
    triBill (resample x w) j + triBill (resample x w) l + triBill (resample x w) r:=by
  let y:=resample x w
  have aux(i:Fin n):
      |c3 y j l r i-(c3 x j l r i*w i^3)|≤
      triRow y j i+triRow y l i+triRow y r i:=by
    have a(h:Fin p):centeredDesign id y i h=y i h/√n-av id y h/√n:=by
      simp [centeredDesign,av,sub_div]
    have b(h:Fin p):y i h/√n=w i*centeredDesign id x i h:=by simp [y,resample,centeredDesign,mul_div_assoc]
    have m:c3 x j l r i*w i^3=y i j/√n*(y i l/√n)*(y i r/√n):=by
      simp only [b,c3];ring
    rw [m]
    simp only [c3,triRow,a]
    exact tri_aux ..
  have u:=sum_le_sum (s:=univ) fun i _=>aux i
  rw [sum_add_distrib,sum_add_distrib] at u
  have g:=(abs_sum_le_sum_abs ..).trans (u.trans (add_le_add (add_le_add (tri_sum y j)
    (tri_sum y l)) (tri_sum y r)))
  rw [sum_sub_distrib] at g
  exact g

theorem centering_charge [NeZero n] {P:ProbabilityMeasure (Vec p)} (wt:weightClass ν B)
    (data:dataClass P M κ U) (j l r:Fin p):
    Charge ((sample P n).prod (sample ν n)) (fun z=>centeringError z j l r)
      (3*(1+34*(16*B^4*M))/n):=by
  have g:=((tri_charge (n:=n) wt data j).add (tri_charge wt data l)).add (tri_charge wt data r)
  have f:=RefitGram.charge_mono g
    (show Measurable (fun z:Rows n p×Vec n=>centeringError z j l r) by
      unfold centeringError weightedMoment c3 centeredDesign resample;fun_prop)
    (fun _=>abs_nonneg _) (fun _=>centering_path ..)
  exact ⟨f.meas,f.nn,f.int,f.est.trans_eq (by ring)⟩

def centeringBlock (J:Finset (Fin p)) (x:Rows n p × Vec n):=
  ∑a,∑b,∑c,centeringError x (coreIndex J a) (coreIndex J b) (coreIndex J c)

def centeringBill (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) (x:Rows n p × Vec n):=
  ∑J:Finset (Fin p),weight A s (exp 7) J*(1+J.card)^3*centeringBlock J x

theorem centering_total [NeZero p] {P:ProbabilityMeasure (Vec p)} {η:ℝ}
    (data:dataClass P M κ U) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω)
    {x:Ω→Rows n p × Vec n} {R:ℝ} (rn:0≤R)
    (g:∀i j l,Charge μ (fun u=>centeringError (x u) i j l) R):
    Charge μ (fun u=>centeringBill A s (x u)) (sumBudget U η (exp 7)*R):=by
  let W:=weight A s (exp 7)
  let F:=fun (J:Finset (Fin p)) (u:Ω)=>W J*(1+J.card)^3*centeringBlock J (x u)
  have w(J):0≤W J:=weight_nn (exp_nonneg 7) A s J
  have z(J:Finset (Fin p)):Charge μ (F J) (W J*(1+J.card)^3*(J.card*(J.card*(J.card*R)))):=by
    let h:=coreIndex J
    let e:=fun i j l u=>centeringError (x u) (h i) (h j) (h l)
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

end Trilinear
end OrdinaryWildThreeHalves.EvenFit.One
