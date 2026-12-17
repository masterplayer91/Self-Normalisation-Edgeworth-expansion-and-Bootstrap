import Self_Normalized_Bootstrap

noncomputable section
namespace SelfNormalized.RowCoefficient
open MeasureTheory Real Specification Experiments OperatorCylinder
open scoped BigOperators

private theorem one_feature {p} (x:Vec p) (j:Slot p) {B:ℝ} (b:1≤B)
    (h:|x (Index j)|≤B) : |feature x j|≤2*B^(degree j) := by
  cases j with
  | inl i => change |x i|≤2*B^1;simpa using h.trans (show B≤2*B by linarith)
  | inr i =>
    change |x i^2-1|≤2*B^2
    have hh:=pow_le_pow_left₀ (abs_nonneg _) h 2
    simp [Index] at hh
    have hb:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) b 2
    rw [abs_le];constructor <;> nlinarith [sq_nonneg (x i)]

private theorem whole_word {p k} (w:Fin k→Slot p) (x:Vec p) {B:ℝ} (b:1≤B)
    (h:∀i,|x (Index (w i))|≤B) : |mix w x|≤2^k*B^(fullDegree w) := by
  unfold mix fullDegree
  rw [Finset.abs_prod]
  apply (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>one_feature x (w i) b (h i))).trans_eq
  simp [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

private theorem lowPoint {p k} [NeZero k] (w:Fin k→Slot p) (x y:Vec p) {q:ℝ}
    (leabs:∀i, |y i|≤|x i|) (ld:(fullDegree w:ℝ)≤q) :
    |mix w y|≤2^k*(1+∑i,|x (Index (w i))|^q) := by
  classical
  obtain ⟨i,_,mi⟩:=Finset.univ.exists_max_image (fun j=>|x (Index (w j))|) Finset.univ_nonempty
  let M:=|x (Index (w i))|
  let B:=max 1 M
  have b1:1≤B:=le_max_left _ _
  have b0:0≤B:=by linarith
  have bp:|mix w y|≤2^k*B^(fullDegree w):=whole_word w y b1 (fun j=>
    (leabs _).trans ((mi j (Finset.mem_univ _)).trans (le_max_right _ _)))
  have S0:0≤∑j,|x (Index (w j))|^q:=Finset.sum_nonneg fun _ _=>rpow_nonneg (abs_nonneg _) _
  have S:M^q≤∑j,|x (Index (w j))|^q:=Finset.single_le_sum
    (fun j _=>rpow_nonneg (abs_nonneg (x (Index (w j)))) q) (Finset.mem_univ i)
  apply bp.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le b1 ld).trans
  by_cases hm:M≤1
  · simp [B,max_eq_left hm,S0]
  · rw [show B=M from max_eq_right (le_of_not_ge hm)];linarith

private theorem shrink (τ x:ℝ) : |EndpointVariance.truncate τ x|≤|x| := by
  unfold EndpointVariance.truncate;split_ifs <;> simp [abs_nonneg]

/-- Scalar coefficient of a nonempty ordered row word. -/
def raw {p k} (P:RowLaw p) (w:Fin k→Slot p) :=
  (∫ x,mix w x ∂(P:Measure (Vec p)))/(k.factorial:ℝ)

def clipped {p k} (P:RowLaw p) (w:Fin k→Slot p) (τ:ℝ) :=
  (∫ x,mix w (cutVec τ x) ∂(P:Measure (Vec p)))/(k.factorial:ℝ)

/-- The exact coefficients in the ordered row exponential, including the
reciprocal slot factorial and scatter centering. -/
theorem physicalRowBounds {p k} [NeZero k] (P:RowLaw p) (w:Fin k→Slot p)
    {q τ M:ℝ} (hq:0≤q) (ht:1≤τ) (moment:momentBound P q M) :
    let d:=fullDegree w
    let K:ℝ:=2^(k+1)*(1+k*M)
    ((d:ℝ)≤q → |raw P w|≤K ∧ |clipped P w τ|≤K ∧
      |clipped P w τ-raw P w|≤K*τ^((d:ℝ)-q)) ∧
    (q≤(d:ℝ) → |clipped P w τ|≤K*τ^((d:ℝ)-q)) := by
  intro d K
  let μ:Measure (Vec p):=P
  let g:=fun x:Vec p=>1+∑i,|x (Index (w i))|^q
  have ig:Integrable g μ:=(integrable_const _).add (integrable_finset_sum _ (fun i _=>(moment _).1))
  have I:(∫x,g x ∂μ)≤1+k*M:=by
    dsimp [g];rw [integral_add (integrable_const _) (integrable_finset_sum _ fun i _=>(moment _).1),
      integral_const,integral_finset_sum _ (fun i _=>(moment _).1)]
    simp only [measureReal_univ_eq_one,smul_eq_mul,one_mul]
    exact add_le_add_left ((Finset.sum_le_sum fun i _=>(moment (Index (w i))).2).trans_eq (by simp)) _
  have M0:0≤M:=(integral_nonneg (fun x=>rpow_nonneg (abs_nonneg (x (Index (w 0)))) q)).trans (moment _).2
  have S0:0≤1+k*M:=by positivity
  have m1 (i:Slot p) : Measurable (fun x:Vec p=>feature x i):=by
    cases i <;> simp only [feature,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have mc:Measurable (cutVec (p:=p) τ):=by
    apply measurable_pi_lambda;intro i
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const) measurable_const).comp (measurable_pi_apply i)
  have mf:Measurable (mix w):=Finset.measurable_prod _ (fun i _=>m1 _)
  have fact:1≤(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have bound {F:Vec p→ℝ} {c:ℝ} (mc:Measurable F) (hc:0≤c) (b:∀x,|F x|≤c*g x) :
      Integrable F μ ∧ |(∫ x,F x ∂μ)/(k.factorial:ℝ)|≤c*(1+k*M) := by
    have fi:Integrable F μ:=(ig.const_mul c).mono' mc.aestronglyMeasurable (ae_of_all _ b)
    have bb:=integral_mono fi.abs (ig.const_mul c) b
    rw [integral_const_mul] at bb
    have ab:=norm_integral_le_integral_norm (f:=F) (μ:=μ)
    simp only [Real.norm_eq_abs] at ab
    rw [abs_div, abs_of_pos (by linarith : 0<(k.factorial:ℝ))]
    exact ⟨fi,(div_le_self (abs_nonneg _) fact).trans (ab.trans (bb.trans (mul_le_mul_of_nonneg_left I hc)))⟩
  have cr:0≤2^(k+1)*τ^((d:ℝ)-q):=mul_nonneg (by positivity) (rpow_nonneg (by linarith) _)
  have rK: (2:ℝ)^k*(1+k*M)≤K:=by dsimp [K];rw [pow_succ];nlinarith [mul_nonneg (show 0≤(2:ℝ)^k by positivity) S0]
  constructor
  · intro ld
    have a:=bound mf (c:=(2:ℝ)^k) (by positivity) (fun x=>lowPoint w x x (fun _=>le_rfl) ld)
    have b:=bound (mf.comp mc) (c:=(2:ℝ)^k) (by positivity) (fun x=>lowPoint w x _ (fun i=>shrink τ (x i)) ld)
    have c:=bound ((mf.comp mc).sub mf) cr (fun x=>(mixed_feature_cutoff_pointwise w x hq ht).1 ld)
    refine ⟨a.2.trans rK,b.2.trans rK,?_⟩
    change |(∫ x,mix w (cutVec τ x) ∂μ)/_ - (∫ x,mix w x ∂μ)/_|≤_
    change |(∫ x,(mix w ∘ cutVec τ) x ∂μ)/_ - (∫ x,mix w x ∂μ)/_|≤_
    rw [←sub_div,←integral_sub b.1 a.1]
    exact c.2.trans_eq (by dsimp [K];ring)
  · intro hd
    have c:=bound (mf.comp mc) cr (fun x=>(mixed_feature_cutoff_pointwise w x hq ht).2 hd)
    exact c.2.trans_eq (by dsimp [K];ring)


theorem rowConstant {k d:ℕ} {M:ℝ} (hk:1≤k) (kd:k≤d) (hm:0≤M) :
    2^(k+1)*(1+k*M) ≤ (4*(1+M))^d := by
  have e:(2:ℝ)^(k+1)≤4^k:=calc
    _≤2^(2*k):=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k+1≤2*k by omega)
    _=4^k:=by rw [pow_mul];norm_num
  have h1:1≤4*(1+M):=by linarith
  have b:=mul_le_mul e (one_add_mul_le_pow (by linarith : -2≤M) k) (by positivity) (by positivity)
  rw [←mul_pow] at b
  exact b.trans (pow_le_pow_right₀ h1 kd)

variable {α:Type*}
/-- Prefix the first component of an ordered composition. -/
def extend (a:α) : List (List α)→List (List α)
  | []=>[[a]]
  | b::bs=>(a::b)::bs

/-- All ordered decompositions of a word into nonempty contiguous blocks. -/
def cuts : List α→List (List (List α))
  | []=>[[]]
  | [a]=>[[[a]]]
  | a::b::xs=>(cuts (b::xs)).flatMap fun g=>[[a]::g,extend a g]

@[simp] theorem extendFlatten (a:α) (gs:List (List α)) :
    (extend a gs).flatten=a::gs.flatten:=by cases gs <;> simp [extend]

theorem cutsFlatten (ws:List α) (gs:List (List α)) (hg:gs∈cuts ws) : gs.flatten=ws:=by
  induction ws using cuts.induct generalizing gs with
  | case1 => simp [cuts] at hg;subst gs;rfl
  | case2 a => simp [cuts] at hg;subst gs;rfl
  | case3 a b xs ih =>
    simp only [cuts,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hg
    obtain ⟨g,hg,(rfl|rfl)⟩:=hg
    · simp [ih g hg]
    · rw [extendFlatten,ih g hg]

theorem cutsNonempty (ws:List α) (gs:List (List α)) (hg:gs∈cuts ws) :
    ∀ v∈gs, v≠[]:=by
  induction ws using cuts.induct generalizing gs with
  | case1 => simp [cuts] at hg;subst gs;simp
  | case2 a => simp [cuts] at hg;subst gs;simp
  | case3 a b xs ih =>
    simp only [cuts,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hg
    obtain ⟨g,hg,(rfl|rfl)⟩:=hg
    · simpa using ih g hg
    · cases g with
      | nil=>simp [extend]
      | cons a' g' =>
        simp only [extend,List.mem_cons,forall_eq_or_imp,List.cons_ne_nil,true_and]
        exact ⟨by simp,fun v hv=>ih _ hg v (List.mem_cons_of_mem _ hv)⟩

theorem cutsCount (ws:List α) : (cuts ws).length = 2^(ws.length-1):=by
  induction ws using cuts.induct with
  | case1=>simp [cuts]
  | case2 a=>simp [cuts]
  | case3 a b xs ih=>
    simp only [cuts,List.length_flatMap,List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd,
      List.map_const',List.sum_replicate,nsmul_eq_mul,ih]
    simp [pow_succ]

def grade (weight:α→ℕ) (ws:List α) := (ws.map weight).sum

@[simp] theorem gradeFlatten (weight:α→ℕ) (gs:List (List α)) :
    grade weight gs.flatten=grade (grade weight) gs:=by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>simp [grade,List.map_append,List.sum_append] at ih ⊢;exact ih

theorem pieceCount (ws:List α) (gs:List (List α)) (hg:gs∈cuts ws) : gs.length≤ws.length:=by
  rw [←cutsFlatten ws gs hg]
  have ne:=cutsNonempty ws gs hg
  clear hg
  induction gs with
  | nil=>simp
  | cons g gs ih=>
    have h:=ne g (by simp)
    have tail:=ih (fun v hv=>ne v (List.mem_cons_of_mem _ hv))
    have l:=List.length_pos_iff.mpr h
    simp only [List.length_cons,List.flatten_cons,List.length_append];omega

private theorem subsetGrade (wt:α→ℕ) (xs:List α) : ∀ a∈xs, wt a≤grade wt xs:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    intro a ha
    rcases List.mem_cons.mp ha with (rfl|h)
    · simp [grade]
    · exact (ih _ h).trans (by simp [grade])

private theorem absProduct {A:ℝ} (hA:0≤A) (f:α→ℝ) (wt:α→ℕ) (xs:List α)
    (bd:∀v∈xs,|f v|≤A^(wt v)) : |(xs.map f).prod|≤A^(grade wt xs) := by
  induction xs with
  | nil=>simp [grade]
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    have b:=mul_le_mul (bd x (by simp)) (ih (fun v hv=>bd v (by simp [hv])))
      (abs_nonneg _) (pow_nonneg hA _)
    simpa [grade,pow_add] using b

/-- A product of raw lower-degree factors compared with the corresponding
truncated product. The derivative may subsequently select arbitrary repeated
coordinate labels. -/
theorem lowProduct {A τ q:ℝ} (hA:0≤A) (ht:1≤τ) (f g:α→ℝ) (wt:α→ℕ) (xs:List α)
    (bd:∀v∈xs,|f v|≤A^(wt v) ∧ |g v|≤A^(wt v) ∧ |f v-g v|≤A^(wt v)*τ^((wt v:ℝ)-q)) :
    |(xs.map f).prod-(xs.map g).prod|≤xs.length*A^(grade wt xs)*τ^((grade wt xs:ℝ)-q):=by
  induction xs with
  | nil=>simp [grade]
  | cons x xs ih=>
    have head:=bd x (by simp)
    have tail (v) (hv:v∈xs):=bd v (List.mem_cons_of_mem _ hv)
    have ih':=ih tail
    have gb:=absProduct hA g wt xs (fun v hv=>(tail v hv).2.1)
    let d:=grade wt xs
    have a:(wt x:ℝ)≤(wt x+d: ℕ):=by exact_mod_cast Nat.le_add_right _ _
    have b:(d:ℝ)≤(wt x+d: ℕ):=by exact_mod_cast Nat.le_add_left _ _
    have E:0≤τ^(((wt x+d:ℕ):ℝ)-q):=Real.rpow_nonneg (by linarith) _
    have ea:=Real.rpow_le_rpow_of_exponent_le ht (sub_le_sub_right a q)
    have eb:=Real.rpow_le_rpow_of_exponent_le ht (sub_le_sub_right b q)
    have e1:=mul_le_mul head.1 (ih'.trans (mul_le_mul_of_nonneg_left eb (by positivity))) (abs_nonneg _) (pow_nonneg hA _)
    have e2:=mul_le_mul (head.2.2.trans (mul_le_mul_of_nonneg_left ea (pow_nonneg hA _))) gb (abs_nonneg _) (mul_nonneg (pow_nonneg hA _) E)
    have eq:f x*(xs.map f).prod-g x*(xs.map g).prod=
       f x*((xs.map f).prod-(xs.map g).prod)+(f x-g x)*(xs.map g).prod:=by ring
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add e1 e2).trans_eq
    have ds:grade wt (x::xs)=wt x+d:=rfl
    rw [ds,pow_add,List.length_cons]
    simp only [Nat.cast_add,Nat.cast_one];dsimp [d];ring

/-- The clipped factors of a high-degree coefficient can collectively spend
one q-moment even if each factor individually has degree below q. -/
theorem clippedProduct {A τ q:ℝ} (hA:0≤A) (ht:1≤τ) (hq:0≤q) (f:α→ℝ) (wt:α→ℕ) (xs:List α)
    (bd:∀v∈xs,|f v|≤A^(wt v)*τ^(max 0 ((wt v:ℝ)-q))) :
    |(xs.map f).prod|≤A^(grade wt xs)*τ^(max 0 ((grade wt xs:ℝ)-q)):=by
  induction xs with
  | nil=>simp [grade,max_eq_left (neg_nonpos.mpr hq)]
  | cons x xs ih=>
    have head:=bd x (by simp)
    have tail:=ih (fun v hv=>bd v (List.mem_cons_of_mem _ hv))
    let d:=grade wt xs
    have ct:0<τ:=by linarith
    have e:max 0 ((wt x:ℝ)-q)+max 0 ((d:ℝ)-q)≤max 0 (((wt x:ℝ)+(d:ℝ))-q):=by
      have u:0≤(wt x:ℝ):=by positivity
      have v:0≤(d:ℝ):=by positivity
      rcases le_total (wt x:ℝ) q with h|h <;> rcases le_total (d:ℝ) q with s|s
      · simp [max_eq_left (sub_nonpos.mpr h),max_eq_left (sub_nonpos.mpr s)]
      · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr s),zero_add]
        exact (by linarith : (d:ℝ)-q≤((wt x:ℝ)+d)-q).trans (le_max_right _ _)
      · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr s),add_zero]
        exact (by linarith : (wt x:ℝ)-q≤((wt x:ℝ)+d)-q).trans (le_max_right _ _)
      · rw [max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr s)]
        exact (by linarith : (wt x:ℝ)-q+((d:ℝ)-q)≤((wt x:ℝ)+d)-q).trans (le_max_right _ _)
    simp only [List.map_cons,List.prod_cons,abs_mul]
    apply (mul_le_mul head tail (abs_nonneg _) (mul_nonneg (pow_nonneg hA _) (rpow_nonneg ct.le _))).trans
    rw [show grade wt (x::xs)=wt x+d from rfl,pow_add,Nat.cast_add]
    change A^wt x*τ^max 0 ((wt x:ℝ)-q)*(A^d*τ^max 0 ((d:ℝ)-q))≤_
    rw [mul_mul_mul_comm,←Real.rpow_add ct]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht e) (by positivity)


def logScale (k:ℕ) : ℝ :=(-1:ℝ)^(k-1)/(k:ℝ)

private theorem logScaleBd (k:ℕ) : |logScale k|≤1 :=by
  cases k with
  | zero=>simp [logScale]
  | succ k=>
    have hk: 0≤((k+1:ℕ):ℝ):=by positivity
    simp only [logScale,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg hk]
    apply (div_le_iff₀ (by positivity)).mpr
    simp

/-- Coefficient of the ordered word in log(1 + row), with all reciprocal
factors. The empty cut has scale zero. -/
def orderedLog (f:List α→ℝ) (w:List α) :=
  ((cuts w).map (fun g=>logScale g.length*(g.map f).prod)).sum

private theorem sumDiff (f g:α→ℝ) (xs:List α) {B:ℝ}
    (h:∀x∈xs,|f x-g x|≤B) : |(xs.map f).sum-(xs.map g).sum|≤xs.length*B :=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show f x+(xs.map f).sum-(g x+(xs.map g).sum)=
      (f x-g x)+((xs.map f).sum-(xs.map g).sum) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (h x (by simp)) (ih (fun v hv=>h v (by simp [hv])))).trans_eq (by ring))

private theorem sumBd (f:α→ℝ) (xs:List α) {B:ℝ}
    (h:∀x∈xs,|f x|≤B) : |(xs.map f).sum|≤xs.length*B:=by
  simpa using sumDiff f (fun _=>0) xs (by simpa using h)

theorem wordLogBounds (wt:α→ℕ) (f g:List α→ℝ) (w:List α) {A τ q:ℝ}
    (hA:0≤A) (ht:1≤τ) (hq:0≤q)
    (low:∀v:List α,v≠[]→(grade wt v:ℝ)≤q→
      |f v|≤A^(grade wt v) ∧ |g v|≤A^(grade wt v) ∧
      |f v-g v|≤A^(grade wt v)*τ^((grade wt v:ℝ)-q))
    (high:∀v:List α,v≠[]→q≤(grade wt v:ℝ)→
      |f v|≤A^(grade wt v)*τ^((grade wt v:ℝ)-q)) :
    let d:=grade wt w
    let count:ℝ:=2^(w.length-1)
    ((d:ℝ)≤q→|orderedLog g w|≤count*A^d ∧
      |orderedLog f w-orderedLog g w|≤count*w.length*A^d*τ^((d:ℝ)-q)) ∧
    (q≤(d:ℝ)→|orderedLog f w|≤count*A^d*τ^((d:ℝ)-q)) :=by
  intro d count
  have wtEq (gs:List (List α)) (hg:gs∈cuts w) : grade (grade wt) gs=d :=
    (gradeFlatten wt gs).symm.trans (congrArg (grade wt) (cutsFlatten w gs hg))
  have cnt:((cuts w).length:ℝ)=count:=by simp [cutsCount,count]
  constructor
  · intro ld
    have pieceLow (gs:List (List α)) (hg:gs∈cuts w) (v:List α) (hv:v∈gs):=
      low v (cutsNonempty _ _ hg _ hv) ((Nat.cast_le.mpr ((subsetGrade (grade wt) gs v hv).trans_eq (wtEq gs hg))).trans ld)
    constructor
    · unfold orderedLog
      apply (sumBd _ _ ?_).trans_eq (by rw [cnt])
      intro gs hg
      rw [abs_mul]
      have bb:=absProduct hA g (grade wt) gs (fun v hv=>(pieceLow gs hg v hv).2.1)
      rw [wtEq gs hg] at bb
      simpa using mul_le_mul (logScaleBd gs.length) bb (abs_nonneg _) zero_le_one
    · unfold orderedLog
      apply (sumDiff _ _ _ (B:=w.length*A^d*τ^((d:ℝ)-q)) ?_).trans_eq (by rw [cnt];ring)
      intro gs hg
      rw [←mul_sub,abs_mul]
      have bb:=lowProduct hA ht f g (grade wt) gs (pieceLow gs hg)
      rw [wtEq gs hg] at bb
      have c:(gs.length:ℝ)≤w.length:=by exact_mod_cast pieceCount w gs hg
      have b':=bb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (pow_nonneg hA _))
        (rpow_nonneg (by linarith) _))
      simpa using mul_le_mul (logScaleBd gs.length) b' (abs_nonneg _) zero_le_one
  · intro hd
    unfold orderedLog
    apply (sumBd _ _ (B:=A^d*τ^((d:ℝ)-q)) ?_).trans_eq (by rw [cnt];ring)
    intro gs hg
    have bb:=clippedProduct hA ht hq f (grade wt) gs (by
      intro v hv
      rcases le_total (grade wt v:ℝ) q with l|h
      · simpa [max_eq_left (sub_nonpos.mpr l)] using (low v (cutsNonempty _ _ hg _ hv) l).1
      · simpa [max_eq_right (sub_nonneg.mpr h)] using high v (cutsNonempty _ _ hg _ hv) h)
    rw [wtEq gs hg,max_eq_right (sub_nonneg.mpr hd)] at bb
    rw [abs_mul]
    simpa using mul_le_mul (logScaleBd gs.length) bb (abs_nonneg _) zero_le_one

/-- Reindex via the actual slot list in the finite noncommutative row jet. -/
theorem physicalLog {p:ℕ} (P:RowLaw p) (w:List (Slot p)) {q τ M:ℝ} (hq:0≤q) (ht:1≤τ)
    (hM:0≤M) (moment:momentBound P q M) :
    let d:=grade degree w
    let B:=4*(1+M)
    let J:ℝ:=2^(w.length-1)
    let f:=fun v:List (Slot p)=>clipped P v.get τ
    let g:=fun v:List (Slot p)=>raw P v.get
    ((d:ℝ)≤q→|orderedLog g w|≤J*B^d ∧
      |orderedLog f w-orderedLog g w|≤J*w.length*B^d*τ^((d:ℝ)-q)) ∧
    (q≤(d:ℝ)→|orderedLog f w|≤J*B^d*τ^((d:ℝ)-q)) :=by
  have dg (v:List (Slot p)): fullDegree v.get=grade degree v:=by
    rw [fullDegree,←List.sum_ofFn]
    simp [grade,Function.comp_def,←List.map_ofFn]
  have kd (v:List (Slot p)):v.length≤grade degree v:=by
    induction v with
    | nil=>simp [grade]
    | cons a v ih=>
      have ha:1≤degree a:=by cases a <;> simp [degree]
      change v.length+1 ≤ degree a+grade degree v;omega
  have B0:0≤4*(1+M):=by linarith
  apply wordLogBounds degree (fun v:List (Slot p)=>clipped P v.get τ) (fun v=>raw P v.get) w B0 ht hq
  · intro v hv ld
    have pos:=List.length_pos_iff.mpr hv
    letI :NeZero v.length:=⟨by omega⟩
    have K:=rowConstant pos (kd v) hM
    have H:=physicalRowBounds P v.get hq ht moment
    rw [dg] at H
    obtain ⟨a,b,c⟩:=H.1 ld
    exact ⟨b.trans K,a.trans K,c.trans (mul_le_mul_of_nonneg_right K (rpow_nonneg (by linarith) _))⟩
  · intro v hv hd
    have pos:=List.length_pos_iff.mpr hv
    letI :NeZero v.length:=⟨by omega⟩
    have K:=rowConstant pos (kd v) hM
    have H:=physicalRowBounds P v.get hq ht moment
    rw [dg] at H
    exact (H.2 hd).trans (mul_le_mul_of_nonneg_right K (rpow_nonneg (by linarith) _))

end SelfNormalized.RowCoefficient
