import PopulationPolynomials

open MeasureTheory ProbabilityTheory Set Real Filter Metric
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder Experiments RowCoefficient

def rareConstant (s:ℕ) (κ M:ℝ) := 1+s*uniformOrderConstant s (gaussianOrderConstant κ) M

private theorem ord0 {s:ℕ} {κ M:ℝ} (hM:0≤M): 0≤uniformOrderConstant s (gaussianOrderConstant κ) M := by
  have hg:0≤gaussianOrderConstant κ:=by unfold gaussianOrderConstant;positivity
  unfold uniformOrderConstant;apply Finset.sum_nonneg;intro _ _
  apply Finset.sum_nonneg;intro _ _;positivity

theorem rareConstant_nonneg (s:ℕ) (κ:ℝ) {M:ℝ} (hM:0≤M) : 0≤rareConstant s κ M := by
  unfold rareConstant;have := ord0 (s:=s) (κ:=κ) hM;positivity

/-- Every signed expansion is small on small Gaussian rectangles,
uniformly over the full small-error regime. -/
theorem rare_expansion {p s n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {q M κ K:ℝ} (lo:(s+1:ℕ)≤q) (hM:0≤M) (hk:0<κ) (hK:0<K)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B)
    (reg:wScale n p ≤1) :
    |expansion P A B s n|≤rareConstant s κ M * sqrt (gaussianBoundary A B 0) := by
  let G:=gaussianBoundary A B 0
  let E:=uniformOrderConstant s (gaussianOrderConstant κ) M
  have gp:0≤G:=ENNReal.toReal_nonneg
  have gu:G≤1:=measureReal_le_one
  have gs:G≤sqrt G:=by
    have s1:sqrt G≤1:=by simpa only [sqrt_one] using sqrt_le_sqrt gu
    nlinarith [sq_sqrt gp,mul_nonneg (sqrt_nonneg G) (sub_nonneg.mpr s1)]
  have ep:0≤E:=ord0 hM
  have wp:0≤wScale n p:=by unfold wScale;apply div_nonneg (Real.rpow_nonneg _ _) (sqrt_nonneg _);unfold ell;positivity
  let c (k:ℕ):=((sqrt n)⁻¹)^(k+1)*signedCoefficient P A B s (k+1)
  have b (k:ℕ) (h:k∈Finset.range (s-1)) : |c k|≤E*sqrt G := by
    have z:=retainedPopulationCoefficients hn hp P A B lo hM hk hK std mom sp fac rect (j:=k+1) (by
      have hm:=Finset.mem_range.mp h;omega)
    exact z.trans (mul_le_of_le_one_right (mul_nonneg ep (sqrt_nonneg G)) (pow_le_one₀ wp reg))
  change |G+∑k∈Finset.range (s-1),c k|≤_
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg gp]
  have summ: |∑k∈Finset.range (s-1),c k|≤(s:ℝ)*(E*sqrt G) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum b).trans
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg ep (sqrt_nonneg G))
    exact_mod_cast Nat.sub_le s 1
  dsimp [rareConstant];change G+_≤(1+s*E)*sqrt G
  linarith

theorem signed_small_pair {p s n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {q M κ K:ℝ} (lo:(s+1:ℕ)≤q) (hM:0≤M) (hk:0<κ) (hK:0<K)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) {B E:Set (Vec p)} (rB:isRectangle B) (rE:isRectangle E)
    (reg:wScale n p≤1) {u:ℝ} (u0:0≤u)
    (small:gaussianBoundary A B 0≤u^2) (enlarged:gaussianBoundary A E 0≤u^2) :
    |expansion P A B s n|+|expansion P A E s n|≤2*rareConstant s κ M*u := by
  have s (T:Set (Vec p)) (r:isRectangle T) (b:gaussianBoundary A T 0≤u^2) :
      |expansion P A T s n|≤rareConstant s κ M*u := by
    apply (rare_expansion hn hp P A lo hM hk hK std mom sp fac r reg).trans
    apply mul_le_mul_of_nonneg_left _ (rareConstant_nonneg _ _ hM)
    simpa [sqrt_sq u0] using sqrt_le_sqrt b
  linarith [s B rB small,s E rE enlarged]

def faceInterval (h:ℝ) (s:Bool):Set ℝ:=if s then Iic h else Ici (-h)
def faceSet {p:ℕ} (h:ℝ) (a:Fin p×Bool):Set (Vec p):={x|x a.1∈faceInterval h a.2}
def clippedFaces {p:ℕ} (h:ℝ) (B:Set (Vec p)) (S:Finset (Fin p×Bool)):Set (Vec p) :=
    {x|x∈B ∧ ∀a∈S,x∈faceSet h a}
def cube {p:ℕ} (h:ℝ):Set (Vec p):={x|∀i,|x i|≤h}

theorem rect_measurable {p} {B:Set (Vec p)} (rb:isRectangle B):MeasurableSet B := by
  obtain ⟨I,hi,rfl⟩:=rb
  have h:=MeasurableSet.univ_pi (fun i=>(hi i).measurableSet)
  convert h using 1;ext x;simp

theorem rect_inter {p} {B E:Set (Vec p)} (rB:isRectangle B) (rE:isRectangle E):isRectangle (B∩E):=by
  obtain ⟨I,hi,rfl⟩:=rB;obtain ⟨J,hj,rfl⟩:=rE
  refine ⟨fun i=>I i∩J i,fun i=>(hi i).inter (hj i),?_⟩
  ext x;simp [forall_and]

private theorem single_rect {p} (i:Fin p) (S:Set ℝ) (hS:OrdConnected S):isRectangle {x:Vec p|x i∈S} := by
  let I (j:Fin p):Set ℝ:=if j=i then S else univ
  refine ⟨I,fun j=>?_,?_⟩
  · dsimp [I];split
    · exact hS
    · infer_instance
  · ext x;change x i∈S ↔ ∀j,x j∈I j
    constructor
    · intro h j;by_cases e:j=i
      · simpa [I,e] using h
      · simp [I,e]
    · intro h;simpa [I] using h i

theorem face_rect {p} (h:ℝ) (a:Fin p×Bool) : isRectangle (faceSet h a) ∧ isRectangle (faceSet h a)ᶜ := by
  obtain ⟨i,s⟩:=a;cases s
  · constructor
    · exact single_rect i (Ici (-h)) inferInstance
    · convert single_rect i (Iio (-h)) inferInstance using 1;ext x;simp [faceSet,faceInterval]
  · constructor
    · exact single_rect i (Iic h) inferInstance
    · convert single_rect i (Ioi h) inferInstance using 1;ext x;simp [faceSet,faceInterval]

private theorem clip_add {p} (h:ℝ) (B:Set (Vec p)) (S:Finset (Fin p×Bool)) (a:Fin p×Bool) :
    clippedFaces h B (insert a S)=clippedFaces h B S∩faceSet h a :=by ext x;simp [clippedFaces];tauto

theorem clip_rect {p} (h:ℝ) {B:Set (Vec p)} (rB:isRectangle B) (S:Finset (Fin p×Bool)):
    isRectangle (clippedFaces h B S) := by
  induction S using Finset.induction_on with
  | empty=>simpa [clippedFaces] using rB
  | @insert a S _ ih=>rw [clip_add];exact rect_inter ih (face_rect h a).1

theorem all_faces {p} (h:ℝ) (B:Set (Vec p)) : clippedFaces h B Finset.univ=B∩cube h := by
  ext x
  change (x∈B∧∀a∈Finset.univ,x∈faceSet h a)↔ x∈B∧∀i,|x i|≤h
  apply and_congr_right;intro _
  constructor
  · intro hh i
    exact abs_le.mpr ⟨hh (i,false) (Finset.mem_univ _),hh (i,true) (Finset.mem_univ _)⟩
  · intro hh a _;rcases a with ⟨i,s⟩;cases s
    · exact (abs_le.mp (hh i)).1
    · exact (abs_le.mp (hh i)).2

theorem normal_tail {h:ℝ} (hh:0≤h) :
    normal.real {x:ℝ | h < abs x} ≤ 2*exp (-h^2/4) := by
  let Q:Set ℝ:={x:ℝ | h < abs x}
  have hQ:MeasurableSet Q:=measurableSet_lt measurable_const measurable_id.abs
  have mono: (∫_ in Q,exp (h^2/4) ∂normal)≤∫x in Q,quarter x ∂normal :=by
    apply setIntegral_mono_on (integrable_const _) quarter_integrable.restrict hQ
    intro x hx;apply exp_le_exp.mpr
    change h < |x| at hx
    nlinarith [sq_abs x,mul_nonneg (sub_nonneg.mpr hx.le) (show 0≤h+|x| by positivity)]
  rw [setIntegral_const,smul_eq_mul] at mono
  have top:=setIntegral_le_integral (s:=Q) quarter_integrable (ae_of_all _ fun x=>(exp_pos (x^2/4)).le)
  rw [quarter_mass] at top
  have h2:sqrt 2≤2:=by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have h3:=mul_le_mul_of_nonneg_right (mono.trans (top.trans h2)) (exp_pos (-(h^2/4))).le
  simpa [mul_assoc,←exp_add,neg_div] using h3

private theorem face_tail {p} (A:Matrix (Fin p) (Fin p) ℝ) (diag:∀i,(A*A.transpose) i i=1)
    {h:ℝ} (hh:0≤h) (a:Fin p×Bool) {T:Set (Vec p)} (ht:MeasurableSet T) (sub:T⊆(faceSet h a)ᶜ) :
    sqrt (gaussianBoundary A T 0) ≤ 2*exp (-h^2/8) := by
  let law:=ProjectedSandwich.factorLaw A
  let S:Set ℝ:={x | h < abs x}
  have ms:MeasurableSet S:=measurableSet_lt measurable_const measurable_id.abs
  have inclusion : T ⊆ (fun x:Vec p=>x a.1) ⁻¹' S :=by
    intro x hx
    have out:=sub hx;change h < |x a.1|
    by_contra! hh
    exact out (by cases e:a.2 <;> simp [faceSet,faceInterval,e,(abs_le.mp hh).1,(abs_le.mp hh).2])
  have marg:=ProjectedSandwich.factorLaw_marginal A diag a.1
  have eq: law.real ((fun x:Vec p=>x a.1) ⁻¹' S)=normal.real S := by
    rw [←map_measureReal_apply (measurable_pi_apply a.1) ms];unfold law;rw [marg]
  have b:= (measureReal_mono (μ:=law) inclusion).trans_eq eq
  rw [ProjectedSandwich.factorLaw_boundary A T ht] at b
  have point:2*exp (-h^2/4)≤(2*exp (-h^2/8))^2 :=by
    rw [mul_pow,pow_two (exp _),←exp_add,show -h^2/8+-h^2/8= -h^2/4 by ring]
    nlinarith [exp_pos (-h^2/4)]
  have out:=sqrt_le_sqrt (b.trans ((normal_tail hh).trans point))
  simpa [sqrt_sq (by positivity : 0≤2*exp (-h^2/8))] using out

/-- Exact signed cropping: each successive cut removes one hyperrectangle.
The nonasymptotic coefficient is uniform in the initial rectangle. -/
theorem signed_crop_bound {p s n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {q M κ K h:ℝ} (lo:(s+1:ℕ)≤q) (hM:0≤M) (hk:0<κ) (hK:0<K) (hh:0≤h)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B)
    (reg:wScale n p≤1) :
    |expansion P A B s n-expansion P A (B∩cube h) s n| ≤ 4*p*rareConstant s κ M*exp (-h^2/8) := by
  let C:=rareConstant s κ M
  let E:=2*C*exp (-h^2/8)
  let F (T:Set (Vec p)):=expansion P A T s n
  have hC:0≤C:=rareConstant_nonneg _ _ hM
  have diag (i:Fin p):(A*A.transpose) i i=1:=(fac i i).trans (std i).2
  obtain ⟨f,mf,fi,rep⟩:=actual_expansion_density P A hk hK sp fac s n
  have diff (S:Finset (Fin p×Bool)) (a:Fin p×Bool) :
      |F (clippedFaces h B S)-F (clippedFaces h B (insert a S))|≤ E :=by
    let T:=clippedFaces h B S
    let V:=T∩(faceSet h a)ᶜ
    have rT:=clip_rect h rect S
    have rV:isRectangle V:=rect_inter rT (face_rect h a).2
    have rc:=clip_rect h rect (insert a S)
    have r:=setIntegral_union (s:=clippedFaces h B (insert a S)) (t:=V) (μ:=volume)
      (show Disjoint _ V by rw [clip_add];exact disjoint_left.mpr (fun _ x y=>y.2 x.2))
      (rect_measurable rV) fi.restrict fi.restrict
    have cover:clippedFaces h B (insert a S)∪V=T:=by rw [clip_add];ext x;simp only [V,mem_union,mem_inter_iff,mem_compl_iff];tauto
    have exact_add:F T=F (clippedFaces h B (insert a S))+F V:=by
      change expansion P A T s n = expansion P A _ s n + expansion P A V s n
      have addi:=r
      rw [cover] at addi
      exact (rep T (rect_measurable rT)).trans (addi.trans (congrArg₂ (·+·) (rep _ (rect_measurable rc)).symm (rep V (rect_measurable rV)).symm))
    change |F T-F (clippedFaces h B (insert a S))|≤E
    rw [exact_add,add_sub_cancel_left]
    have env:=rare_expansion hn hp P A lo hM hk hK std mom sp fac rV reg
    have gt:=face_tail A diag hh a (rect_measurable rV) (fun _ hx=>hx.2)
    apply env.trans
    dsimp only [E];nlinarith [mul_le_mul_of_nonneg_left gt hC]
  have total (S:Finset (Fin p×Bool)) : |F B-F (clippedFaces h B S)|≤(S.card:ℝ)*E :=by
    induction S using Finset.induction_on with
    | empty=>simp [clippedFaces]
    | @insert a S ha ih=>
      rw [Finset.card_insert_of_not_mem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_sub_le (F B) (F (clippedFaces h B S)) _).trans (add_le_add ih (diff S a))
  have result:=total Finset.univ
  rw [all_faces] at result
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at result
  apply result.trans_eq;dsimp [E,C];ring

end SelfNormalized.GrowingGaussian
