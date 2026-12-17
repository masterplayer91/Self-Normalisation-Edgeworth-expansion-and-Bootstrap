import CappedTensorPrice
import CubicLevelControl
import OneSidedLevelJets
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian

theorem cube_coefficient_sub {p}(j:CubicKind)(s:Entries p×ℝ)(T U:Tensor3 p):
    cubicValue j (s,T-U)=cubicValue j (s,T)-cubicValue j (s,U):=by
  have ft(i j k):fittedThird (s,T-U) i j k=fittedThird (s,T) i j k-fittedThird (s,U) i j k:=by
    unfold fittedThird;simp only [Pi.sub_apply,sub_div]
  have E(a b c d:ℝ):(a-b)+(c-d)=(a+c)-(b+d):=by ring
  have raw:rawCubic (s,T-U)=rawCubic (s,T)-rawCubic (s,U):=by
    unfold rawCubic
    simp only [ft,E,sub_mul,mul_sub,Finset.sum_sub_distrib]
    ring
  cases j with
  | raw=>exact raw
  | quant=>change -(rawCubic (s,T-U))/_=_;rw [raw];unfold cubicValue quantCubic;ring
  | bias=>
    change biasCubic (s,T-U)=biasCubic (s,T)-biasCubic (s,U)
    let V:=fun (W:Tensor3 p) (k i j:Fin p)=>fittedThird (s,W) k i j-
      CubeDensityChart.corrEntries s.1 i j*(fittedThird (s,W) k i i+fittedThird (s,W) k j j)/2
    have Vsub(k i j):V (T-U) k i j=V T k i j-V U k i j:=by dsimp only [V];simp only [ft];ring
    let B:=fun (W:Tensor3 p)=>∑k,(∑l,criticalMark [k,l] s)*(∑i,∑j,criticalMark [i,j] s*V W k i j)
    have bsub:B (T-U)=B T-B U:=by
      dsimp only [B];simp only [Vsub,mul_sub,Finset.sum_sub_distrib]
    change B (T-U)/(2*fittedDensity s)=B T/(2*fittedDensity s)-B U/(2*fittedDensity s)
    rw [bsub,sub_div]

theorem chosen_shift_lipschitz (p:ℕ){κ Λ η:ℝ}(kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(b:Bool):
    ∃C:ℝ,0<C ∧ ∀(S:Entries (p+1))(a:ℝ),(S,a)∈spectralClass (p+1) κ Λ η 1→∀T U:Tensor3 (p+1),
      |chosenShift b ((S,a),T)-chosenShift b ((S,a),U)|≤C*‖T-U‖:=by
  obtain ⟨q,qp,quant⟩:=cubic_level_control (p:=p) kp Lp ep eu .quant
  obtain ⟨v,vp,bias⟩:=cubic_level_control (p:=p) kp Lp ep eu .bias
  obtain ⟨_,D,_,dp,den⟩:=uniform_level_tangent p (B:=1) kp Lp ep eu
  refine ⟨q+v*D,add_pos_of_pos_of_nonneg qp (mul_nonneg vp.le dp),?_⟩
  intro S a sa T U
  have dif(j:CubicKind):|cubicValue j ((S,a),T)-cubicValue j ((S,a),U)|=|cubicValue j ((S,a),T-U)|:=by rw [cube_coefficient_sub]
  have q0:= (quant S (T-U) a a sa sa.2.1).1
  have v0:= (bias S (T-U) a a sa sa.2.1).1
  rw [←dif] at q0 v0
  change |quantCubic ((S,a),T)-quantCubic ((S,a),U)|≤_ at q0
  change |biasCubic ((S,a),T)-biasCubic ((S,a),U)|≤_ at v0
  cases b with
  | false=>
    apply q0.trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg vp.le dp)) (norm_nonneg _)
  | true=>
    change |doubleCubic ((S,a),T)-doubleCubic ((S,a),U)|≤_
    unfold doubleCubic
    have eq(x y w z k:ℝ):(x-w/k)-(y-z/k)=(x-y)-(w-z)*k⁻¹:=by ring
    rw [eq]
    apply (abs_sub ..).trans
    rw [abs_mul]
    exact (add_le_add q0 (mul_le_mul v0 (den _ _ sa).1 (abs_nonneg _) (mul_nonneg vp.le (norm_nonneg _)))).trans_eq (by ring)

theorem chosen_shift_smul {p}(s:Entries p×ℝ)(T:Tensor3 p)(h:ℝ)(b:Bool):
    chosenShift b (s,h • T)=h*chosenShift b (s,T):=by
  have q:=cubic_value_smul .quant s T h
  have v:=cubic_value_smul .bias s T h
  change quantCubic (s,h•T)=h*quantCubic (s,T) at q
  change biasCubic (s,h•T)=h*biasCubic (s,T) at v
  cases b
  · exact q
  · change doubleCubic (s,h•T)=h*doubleCubic (s,T);unfold doubleCubic;rw [q,v];ring

theorem fitted_corner_price_uniform (p:ℕ){κ Λ η K:ℝ}(kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(kp₂:0<K)(b:Bool):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)
      (mx:Measurable X)(mr:Measurable r){h U:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
      (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀i,∫w,X w i ∂μ=0)(a:ℝ),
      let R:=secondRow μ X;let z:=upperScatterRadius (R,a)
      (R,a)∈spectralClass (p+1) κ Λ η 1→
      ‖(fittedCorner b μ X a h-(fun _=>z))-(fun _=>h*chosenShift b ((R,a),thirdRow μ X))‖≤C*(h^2*∫w,r w^4 ∂μ):=by
  obtain ⟨C,cp,bnd⟩:=chosen_shift_lipschitz p kp Lp ep eu b
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ X r mx mr h U hp rx cap e2 mean a R z sa
  have esti:=capped_tensor_price μ X r mx mr hp kp₂ rx cap e2
  have bg:=bnd R a sa (cubePart (meanFaceCell μ X h)) (h • thirdRow μ X)
  have z0:0≤h^2*∫w,r w^4 ∂μ:=mul_nonneg (sq_nonneg _) (integral_nonneg (fun w=>by positivity))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg cp.le z0)).2;intro i
  rw [fitted_corner_exact μ X a h b mean sa.2.2.2.1]
  change |(z+chosenShift b ((R,a),cubePart (meanFaceCell μ X h))-z)-h*chosenShift b ((R,a),thirdRow μ X)|≤_
  rw [add_sub_cancel_left,←chosen_shift_smul]
  exact bg.trans (mul_le_mul_of_nonneg_left esti.2 cp.le)
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.fitted_corner_price_uniform
