import SelfNormalized.Section818SingletonGram
import SelfNormalized.Section818SingletonTail
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
set_option maxHeartbeats 1400000
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
variable {n p k : ℕ} {M κ U Q L z s t D : ℝ} {P:ProbabilityMeasure (Vec p)}
  {A:Matrix (Fin p) (Fin p) ℝ}

def scalarPrice (Q L:ℝ) := gramPrice Q * tailPrice L

theorem scalarPrice_nn (Q L:ℝ) : 0 ≤ scalarPrice Q L :=
  mul_nonneg (zero_le_one.trans (gramPrice_one Q)) (tailPrice_nn L)

theorem bill_sum [NeZero n] [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑ b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) (S:Finset (Fin p))
    (means:∀ j∈S, |(∑ i,x i j)/(n:ℝ)| ≤ Q*√(logSize n p)/√n)
    (ru:rate n p≤1) (sn:0≤s) (tn:0≤t) (near:|min s t-s| *(1+|s|)≤1)
    (tu:t≤L*√(logSize n p)) (zn:0≤z) :
    z*(∑ j∈S, exp (-t^2/2)*(1+t)*bill (logSize n p)
      (fun i=>centeredDesign (fun _:Fin 1=>j) x i 0)) ≤
      scalarPrice Q L * allWidth n P A s z 1 x := by
  let D:=logSize n p
  let T:=fun J : Finset (Fin p) =>
    weight A s z J * width (1*(1+J.card)*√D) (pop (coreIndex J) P) (coreIndex J) x
  let one:=fun j:Fin p=>({j}:Finset (Fin p))
  have one_one : Function.Injective one := by intro i j h;simpa [one] using h
  have sel : ∑ j∈S,T (one j) ≤ allWidth n P A s z 1 x := by
    rw [←Finset.sum_image one_one.injOn]
    exact sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (weight_nn zn _ _ _) (width_nn ..))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sel (scalarPrice_nn Q L))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have eq : coreIndex (one j) = fun _=>j := by
    funext b
    exact Finset.mem_singleton.mp ((one j).orderEmbOfFin_mem rfl b)
  let J:=fun _:Fin 1=>j
  let d:=fun i => centeredDesign J x i 0
  let W:=width (1*(1+(1:ℝ))*√D) (pop J P) J x
  have db := bill_width data J x 0 (means j hj) ru
  have q : T (one j) = (2*z)*normalTail s*W := by
    unfold T
    rw [eq]
    simp only [one,weight_one data fac, Finset.card_singleton,Nat.cast_one]
    rfl
  rw [q]
  have dh : 1 ≤ D := logSize_ge_one n p
  have nt : 0≤normalTail s := measureReal_nonneg
  have bn := bill_nn (zero_le_one.trans dh) d
  have ew := near_price dh sn tn near tu
  have t0 := tailPrice_nn L
  have wn : 0≤W:=width_nn ..
  have gn := zero_le_one.trans (gramPrice_one Q)
  calc
    _ ≤ z*(tailPrice L * D * normalTail s * bill D d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ew bn) zn
    _ = z*tailPrice L*normalTail s*(D*bill D d) := by ring
    _ ≤ z*tailPrice L*normalTail s*(gramPrice Q*W) :=
      mul_le_mul_of_nonneg_left db (by positivity)
    _ ≤ _ := by unfold scalarPrice; linarith only [show 0≤z*tailPrice L*normalTail s*(gramPrice Q*W) by positivity]

end OrdinaryWildThreeHalves.EvenFit.Scatter
