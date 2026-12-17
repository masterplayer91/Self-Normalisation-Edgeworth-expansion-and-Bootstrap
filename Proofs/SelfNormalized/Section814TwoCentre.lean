/-
  Two-centre deletion bound (Theorem 4.2, sixth-moment route, GAP 3).
  The bootstrap of a bootstrap sample has column entries
    w'ᵢ (wᵢ (xᵢⱼ − x̄ⱼ) − ȳⱼ) = Aᵢ − x̄ⱼ B₁ᵢ − ȳⱼ B₂ᵢ,  A = w'w xⱼ, B₁ = w'w, B₂ = w',
  with two random centres. `affineEnergy2` covers every pair of centres by one
  three-dimensional statistic of the remaining rows, and the joint-law deletion price
  of `random_center_deletion6` carries over verbatim.
-/
import SelfNormalized.Section814Omit6

section
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves

/-- Residual of `X` after projecting out `B`. -/
def perpB {ι:Type*} [Fintype ι] (B X:ι→ℝ) : ι→ℝ :=
  fun i => X i - (∑ k, X k * B k) / (∑ k, B k ^ 2) * B i

/-- Two-direction energy: project out `B₂`, then use the one-centre energy. -/
def affineEnergy2 {ι:Type*} [Fintype ι] (A B₁ B₂:ι→ℝ) : ℝ :=
  affineEnergy (perpB B₂ A) (perpB B₂ B₁) + (partialSN univ B₂)^2

theorem perpB_sub {ι:Type*} [Fintype ι] (B A B₁:ι→ℝ) (c:ℝ) :
    perpB B (fun i => A i - c * B₁ i) = fun i => perpB B A i - c * perpB B B₁ i := by
  funext i; unfold perpB
  have : (∑ k, (A k - c * B₁ k) * B k) = (∑ k, A k * B k) - c * ∑ k, B₁ k * B k := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [this, sub_div, mul_div_assoc]; ring

theorem affine2_centering_bound {ι:Type*} [Fintype ι] (A B₁ B₂:ι→ℝ) (c₁ c₂:ℝ) :
    (partialSN univ (fun i => A i - c₁ * B₁ i - c₂ * B₂ i))^2 ≤ affineEnergy2 A B₁ B₂ := by
  have h1 := affine_centering_bound (fun i => A i - c₁ * B₁ i) B₂ c₂
  have e : affineEnergy (fun i => A i - c₁ * B₁ i) B₂ =
      (partialSN univ (fun i => perpB B₂ A i - c₁ * perpB B₂ B₁ i))^2 + (partialSN univ B₂)^2 := by
    rw [← perpB_sub]; rfl
  have h2 := affine_centering_bound (perpB B₂ A) (perpB B₂ B₁) c₁
  unfold affineEnergy2
  calc _ ≤ _ := h1
    _ = _ := e
    _ ≤ _ := by linarith only [h2]

theorem affineEnergy2_measurable {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι]
    (A B₁ B₂:Ω→ι→ℝ) (am:∀i,Measurable (fun x=>A x i)) (b1:∀i,Measurable (fun x=>B₁ x i))
    (b2:∀i,Measurable (fun x=>B₂ x i)) :
    Measurable (fun x=>affineEnergy2 (A x) (B₁ x) (B₂ x)) := by
  unfold affineEnergy2 affineEnergy perpB partialSN; fun_prop

/-- Worst residual probability of the two-direction statistic over one- and two-row witnesses. -/
def affine2LeaveTwoTail {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) (n:ℕ)
    (A B₁ B₂:α→ℝ) (v:ℝ):ℝ:=
  (univ:Finset (Finset (Fin n))).sup' univ_nonempty (fun I=>if I.card=1∨I.card=2 then
    (Measure.pi fun _:{i:Fin n // i∉I}=>(P:Measure α)).real
      {x|v-I.card≤affineEnergy2 (fun i=>A (x i)) (fun i=>B₁ (x i)) (fun i=>B₂ (x i))}
    else 0)

theorem affine2_tail_nonneg {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) (n:ℕ)
    (A B₁ B₂:α→ℝ) (v:ℝ) : 0 ≤ affine2LeaveTwoTail P n A B₁ B₂ v := by
  unfold affine2LeaveTwoTail
  apply le_trans (b:=_) _ (Finset.le_sup' _ (mem_univ (∅:Finset (Fin n))))
  simp

theorem affine2_complement_budget {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) (n:ℕ)
    (A B₁ B₂:α→ℝ) (am:Measurable A) (b1:Measurable B₁) (b2:Measurable B₂)
    (c₁ c₂:(Fin n→α)→ℝ) (v:ℝ) :
    complementBudget P n {x|v≤(partialSN univ (fun i=>A (x i)-c₁ x*B₁ (x i)-c₂ x*B₂ (x i)))^2}
      (affine2LeaveTwoTail P n A B₁ B₂ v) := by
  intro I ic
  let E:Set ({i:Fin n // i∉I}→α):=
    {x|v-I.card≤affineEnergy2 (fun i=>A (x i)) (fun i=>B₁ (x i)) (fun i=>B₂ (x i))}
  refine ⟨E,measurableSet_le measurable_const (affineEnergy2_measurable _ _ _
    (fun i=>am.comp (measurable_pi_apply i)) (fun i=>b1.comp (measurable_pi_apply i))
    (fun i=>b2.comp (measurable_pi_apply i))),?_,?_⟩
  · intro x hx
    have cut:=deleted_rows_sq I (fun i=>A (x i)-c₁ x*B₁ (x i)-c₂ x*B₂ (x i))
    have rem:=complement_score (fun z=>A z-c₁ x*B₁ z-c₂ x*B₂ z) I x
    rw [rem] at cut
    exact (sub_le_iff_le_add'.mpr (hx.trans cut)).trans (affine2_centering_bound _ _ _ _ _)
  · unfold affine2LeaveTwoTail
    have h:=Finset.le_sup' (s:=(univ:Finset (Finset (Fin n)))) (fun T=>if T.card=1∨T.card=2 then
      (Measure.pi fun _:{i:Fin n // i∉T}=>(P:Measure α)).real
        {x|v-T.card≤affineEnergy2 (fun i=>A (x i)) (fun i=>B₁ (x i)) (fun i=>B₂ (x i))} else 0)
      (mem_univ I)
    simpa only [if_pos ic] using h

/-- Two-centre analogue of `random_center_deletion6`. -/
theorem random_center2_deletion6 {α:Type*} [MeasurableSpace α] {n p:ℕ} [NeZero n] [NeZero p]
    (P:ProbabilityMeasure α) (X A B₁ B₂:α→ℝ) (xm:Measurable X) (am:Measurable A)
    (b1:Measurable B₁) (b2:Measurable B₂)
    (c₁ c₂:(Fin n→α)→ℝ) (cm1:Measurable c₁) (cm2:Measurable c₂) (v:ℝ) {M c:ℝ} (cp:0<c) (cu:c≤1/2)
    (ru:rate n p≤1) (fi:Integrable (fun x=>X x^6) (P:Measure α)) (sixth:(∫x,X x^6 ∂(P:Measure α))≤M) :
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    (sample P n).real {x|omitted (fun i=>X (x i)) (c*√(n:ℝ)/(m*D)) (c*√(n:ℝ)/(m*√D))
      (c*√(n:ℝ)/√D) (1/(m*D)) ∧
        v≤(partialSN univ (fun i=>A (x i)-c₁ x*B₁ (x i)-c₂ x*B₂ (x i)))^2}
      ≤ price6 n p M c*affine2LeaveTwoTail P n A B₁ B₂ v := by
  intro D m
  have hm:MeasurableSet {x:Fin n→α|v≤(partialSN univ (fun i=>A (x i)-c₁ x*B₁ (x i)-c₂ x*B₂ (x i)))^2}:=by
    apply measurableSet_le measurable_const;unfold partialSN;fun_prop
  let r:=rate n p
  have D1 : 1≤D := logSize_ge_one n p
  have Dp : 0<D := by linarith
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have rp : 0<r := div_pos (Real.rpow_pos_of_pos Dp _) (sqrt_pos.mpr np)
  have m1 : 1≤m := by
    have y1 : 1≤log (exp 1/r) := by
      rw [Real.log_div (exp_pos _).ne' rp.ne',Real.log_exp]
      linarith [Real.log_nonpos rp.le ru]
    have h : (1:ℕ) ≤ truncOrder r := Nat.one_le_ceil_iff.mpr (by linarith)
    change (1:ℝ) ≤ (truncOrder r:ℝ)
    exact_mod_cast h
  have mp : 0<m := by linarith
  have cap : (c*√(n:ℝ)/(m*√D))^2/(n:ℝ) ≤ (1/(m*D))/2 := by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt Dp.le,sq_sqrt np.le]
    have e : c^2*(n:ℝ)/(m^2*D)/(n:ℝ) = c^2/(m^2*D) := by field_simp; ring
    rw [e]
    have b : 2*c^2 ≤ m := by nlinarith [mul_nonneg cp.le (sub_nonneg.mpr cu)]
    rw [div_div]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (mul_nonneg mp.le Dp.le) (sub_nonneg.mpr b)]
  exact omitted_restricted_price6 P n hn X xm _ hm M _ (1/(m*D)) (c*√(n:ℝ)/(m*D)) (c*√(n:ℝ)/(m*√D))
    (c*√(n:ℝ)/√D) (affine2_complement_budget P n A B₁ B₂ am b1 b2 c₁ c₂ v)
    (affine2_tail_nonneg P n A B₁ B₂ v)
    (by positivity) (by positivity) (by positivity) (by positivity) cap fi sixth

/-- Row law of (data row, first multiplier, second multiplier). -/
def tripleLaw {p:ℕ} (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) :
    ProbabilityMeasure ((Vec p×ℝ)×ℝ) :=
  ⟨((P:Measure (Vec p)).prod (ν:Measure ℝ)).prod (ν:Measure ℝ), inferInstance⟩

/-- **Two-centre joint-law deletion bound.** For data columns omitted by Debraj's rule, the
column of the bootstrap of a bootstrap sample exceeds `√v` with probability at most the
sixth-moment price times the two-direction leave-two tail. -/
theorem discarded_double_winners6 {n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (ν:ProbabilityMeasure ℝ) {M κ K M₆ c:ℝ} (data:Section811.dataClass6 P M κ K M₆) (cp:0<c) (cu:c≤1/2)
    (ru:rate n p≤1) (v:ℝ) (j:Fin p) :
    (((sample P n).prod (sample ν n)).prod (sample ν n)).real
      {z|z.1.1∈omittedColumn c j ∧ v≤(column (resample (resample z.1.1 z.1.2) z.2) j)^2} ≤
      price6 n p M₆ c*affine2LeaveTwoTail (tripleLaw P ν) n (fun z=>z.2*(z.1.2*z.1.1 j))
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
  have he:=random_center2_deletion6 (n:=n) (p:=p) T X A B₁ Prod.snd (by dsimp [X];fun_prop)
    (by dsimp [A];fun_prop) (by dsimp [B₁];fun_prop) measurable_snd C₁ C₂
    (by dsimp only [C₁,X];fun_prop) (by dsimp only [C₂,C₁,X];fun_prop) v cp cu ru xi mom
  let E:={z:(Rows n p×Vec n)×Vec n|z.1.1∈omittedColumn c j ∧
    v≤(column (resample (resample z.1.1 z.1.2) z.2) j)^2}
  have eq:e ⁻¹' E = {x|((fun i=>(x i).1.1)∈omittedColumn c j) ∧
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

end OrdinaryWildThreeHalves
end
end
