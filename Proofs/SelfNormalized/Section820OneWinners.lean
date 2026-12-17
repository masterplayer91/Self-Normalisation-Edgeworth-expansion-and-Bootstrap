import SelfNormalized.Section820OneAmplify
import SelfNormalized.Section814Space3
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
theorem scaled_winners {n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (ν:ProbabilityMeasure ℝ) {M κ K M₆ c:ℝ} (data:Section811.dataClass6 P M κ K M₆) (cp:0<c) (cu:c≤1/2)
    (L:ℝ) (ru:rate n p≤1) (v:ℝ) (j:Fin p) :
    (((sample P n).prod (sample ν n)).prod (sample ν n)).real
      {z|amplify L z.1.1∈omittedColumn c j ∧ v≤(column (resample (resample z.1.1 z.1.2) z.2) j)^2} ≤
      price6 n p (L^6*M₆) c*affine2LeaveTwoTail (tripleLaw P ν) n (fun z=>z.2*(z.1.2*z.1.1 j))
        (fun z=>z.2*z.1.2) Prod.snd v := by
  let Q:=dataWeightLaw P ν
  let T:=tripleLaw P ν
  let e0:=MeasurableEquiv.arrowProdEquivProdArrow (Vec p) ℝ (Fin n)
  let e1:=MeasurableEquiv.arrowProdEquivProdArrow (Vec p×ℝ) ℝ (Fin n)
  have mp0:MeasurePreserving e0 (sample Q n) ((sample P n).prod (sample ν n)):=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _:Fin n=>(P:Measure (Vec p))) (fun _:Fin n=>(ν:Measure ℝ))
  have mp1:MeasurePreserving e1 (sample T n) ((sample Q n).prod (sample ν n)):=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _:Fin n=>(Q:Measure (Vec p×ℝ))) (fun _:Fin n=>(ν:Measure ℝ))
  let e:=e1.trans (MeasurableEquiv.prodCongr e0 (MeasurableEquiv.refl (Vec n)))
  have mp:MeasurePreserving e (sample T n)
      (((sample P n).prod (sample ν n)).prod (sample ν n)):=
    (mp0.prod (MeasurePreserving.id _)).comp mp1
  let X:=fun z:(Vec p×ℝ)×ℝ=>z.1.1 j
  let A:=fun z:(Vec p×ℝ)×ℝ=>z.2*(z.1.2*z.1.1 j)
  let B₁:=fun z:(Vec p×ℝ)×ℝ=>z.2*z.1.2
  let C₁:=fun x:Fin n→(Vec p×ℝ)×ℝ=>(∑i,X (x i))/n
  let C₂:=fun x:Fin n→(Vec p×ℝ)×ℝ=>(∑k,(x k).1.2*((x k).1.1 j-C₁ x))/n
  have xi:Integrable (fun z=>X z^6) (T:Measure ((Vec p×ℝ)×ℝ)):=by
    have h1:=(data.2 j).1.mul_prod (integrable_const (μ:=(ν:Measure ℝ)) (1:ℝ))
    have h2:=h1.mul_prod (integrable_const (μ:=(ν:Measure ℝ)) (1:ℝ))
    simpa only [mul_one,X,T,tripleLaw] using h2
  have mom:(∫z,X z^6 ∂(T:Measure ((Vec p×ℝ)×ℝ)))≤M₆:=by
    change (∫z:(Vec p×ℝ)×ℝ,z.1.1 j^6 ∂((P:Measure (Vec p)).prod (ν:Measure ℝ)).prod (ν:Measure ℝ))≤M₆
    rw [integral_fun_fst (fun x:Vec p×ℝ=>x.1 j^6),integral_fun_fst (fun x:Vec p=>x j^6)]
    simp only [measureReal_univ_eq_one,one_smul]
    exact (data.2 j).2
  have xi':Integrable (fun z=>(L*X z)^6) (T:Measure ((Vec p×ℝ)×ℝ)):=by
    simp only [mul_pow];exact xi.const_mul _
  have mom':(∫z,(L*X z)^6 ∂(T:Measure ((Vec p×ℝ)×ℝ)))≤L^6*M₆:=by
    simp only [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left mom (by positivity)
  have he:=random_center2_deletion6 (n:=n) (p:=p) T (fun z=>L*X z) A B₁ Prod.snd (by dsimp [X];fun_prop)
    (by dsimp [A];fun_prop) (by dsimp [B₁];fun_prop) measurable_snd C₁ C₂
    (by dsimp only [C₁,X];fun_prop) (by dsimp only [C₂,C₁,X];fun_prop) v cp cu ru xi' mom'
  let E:={z:(Rows n p×Vec n)×Vec n|amplify L z.1.1∈omittedColumn c j ∧
    v≤(column (resample (resample z.1.1 z.1.2) z.2) j)^2}
  have eq:e ⁻¹' E = {x|(amplify L (fun i=>(x i).1.1)∈omittedColumn c j) ∧
      v≤(partialSN univ (fun i=>A (x i)-C₁ x*B₁ (x i)-C₂ x*(x i).2))^2}:=by
    ext x
    have hid(i:Fin n):resample (resample (fun k=>(x k).1.1) (fun k=>(x k).1.2)) (fun k=>(x k).2) i j
        =A (x i)-C₁ x*B₁ (x i)-C₂ x*(x i).2:=by
      simp only [resample,A,B₁,C₁,C₂,X]; ring
    have e1x:e x = (((fun k=>(x k).1.1),(fun k=>(x k).1.2)),(fun k=>(x k).2)):=rfl
    simp only [E,Set.mem_preimage,e1x,mem_setOf_eq,column,partialSN,hid]
  change (((sample P n).prod (sample ν n)).prod (sample ν n)).real E ≤ _
  unfold Measure.real;rw [←mp.map_eq,MeasurableEquiv.map_apply,eq]
  exact he


end OrdinaryWildThreeHalves.EvenFit.One
