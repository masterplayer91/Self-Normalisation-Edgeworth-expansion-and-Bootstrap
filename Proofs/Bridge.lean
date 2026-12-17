import RowCoefficient
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder MeasureTheory Real
open scoped BigOperators
variable {α β γ:Type*}

def wordCoefficient {p:ℕ} (l:Terms p) (w:List (Slot p)):ℝ :=
  (l.map (fun z=>if z.2=w then z.1 else 0)).sum

private theorem sumFlat (L:List α) (f:α→List β) (g:β→ℝ) :
    ((L.flatMap f).map g).sum=(L.map fun x=>((f x).map g).sum).sum:=by
  induction L with
  | nil=>simp
  | cons x xs ih=>simp [ih]

private theorem sumFilterOption (L:List α) (f:α→Option β) (g:β→ℝ) :
    ((L.filterMap f).map g).sum=(L.map fun x=>((f x).map g).getD 0).sum:=by
  induction L with
  | nil=>simp
  | cons x xs ih=>cases h:f x <;> simp [h,ih]

theorem fullWordDegree {p} (w:List (Slot p)):fullDegree w.get=grade degree w:=by
  rw [fullDegree,←List.sum_ofFn]
  simp [grade,Function.comp_def,←List.map_ofFn]

theorem lengthLeDegree {p} (v:List (Slot p)):v.length≤grade degree v:=by
  induction v with
  | nil=>simp [grade]
  | cons a v ih=>
    have h:1≤degree a:=by cases a <;> simp [degree]
    change v.length+1≤degree a+grade degree v;omega

/-- Actual rowPlus word coefficient: no overcount even if some of the
coordinates or slot types coincide. -/
theorem rowPlusExact {p} (P:RowLaw p) (w:List (Slot p)) (d:ℕ) :
    wordCoefficient (rowPlus P d) w=
      if 0<d ∧ grade degree w=d then raw P w.get else 0:=by
  classical
  unfold rowPlus wordCoefficient
  by_cases e:d=0
  · subst d;simp
  rw [if_neg e,sumFlat]
  simp_rw [sumFilterOption,Finset.sum_map_toList]
  have inner (k:ℕ):
    (∑v:Fin k→Slot p,
      (Option.map (fun (z:ℝ×List (Slot p))=>if z.2=w then z.1 else 0)
        (if (∑i, degree (v i))=d then some (raw P v,List.ofFn v) else none)).getD 0)=
        if k=w.length ∧ grade degree w=d then raw P w.get else 0:=by
    by_cases hk:k=w.length
    · subst k
      have z: ∀v:Fin w.length→Slot p,v≠w.get →
          (Option.map (fun (z:ℝ×List (Slot p))=>if z.2=w then z.1 else 0)
          (if (∑i, degree (v i))=d then some (raw P v,List.ofFn v) else none)).getD 0=0:=by
        intro v ne
        have :List.ofFn v≠w:=fun h=>ne (List.ofFn_injective (h.trans (List.ofFn_get w).symm))
        split_ifs <;> simp [this]
      rw [Finset.sum_eq_single w.get (fun v _ hv=>z v hv) (by simp)]
      have wd:(∑i,degree (w.get i))=grade degree w:=fullWordDegree w
      by_cases h:grade degree w=d <;> (unfold grade at h; simp [wd,h,grade])
    · have z (v:Fin k→Slot p): List.ofFn v≠w := fun h=>hk (by simpa using congrArg List.length h)
      rw [Finset.sum_eq_zero]
      · simp [hk]
      · intro v _;split_ifs <;> simp [z]
  change ((List.range (d+1)).map (fun k=>∑ v:Fin k→Slot p,
    (Option.map (fun (z:ℝ×List (Slot p))=>if z.2=w then z.1 else 0)
      (if (∑i,degree (v i))=d then some (raw P v,List.ofFn v) else none)).getD 0)).sum=_
  simp_rw [inner]
  rw [←List.sum_toFinset _ List.nodup_range]
  by_cases wg:grade degree w=d
  · have lt:w.length<d+1:=by have h:=lengthLeDegree w;omega
    simp [wg,List.mem_range,lt,Nat.pos_of_ne_zero e]
  · simp [wg]


private theorem atAppend {p} (x y:Terms p) (w:List (Slot p)) :
    wordCoefficient (x++y) w=wordCoefficient x w+wordCoefficient y w:=by simp [wordCoefficient]

private theorem concatIndicator {p} (a b w:List (Slot p)) (ca cb:ℝ) :
    (if a++b=w then ca*cb else 0)=∑i∈Finset.range (w.length+1),
      (if a=w.take i then ca else 0)*(if b=w.drop i then cb else 0):=by
  classical
  by_cases h:a++b=w
  · subst w
    have hit (i:ℕ) (hi:i∈Finset.range ((a++b).length+1)) (ne:i≠a.length):
        a≠(a++b).take i:=by
      intro y
      have eq:=congrArg List.length y
      have le:i≤(a++b).length:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
      rw [List.length_take,min_eq_left le] at eq
      exact ne eq.symm
    rw [Finset.sum_eq_single a.length]
    · simp
    · intro i hi he;simp [hit i hi he]
    · intro nh;exfalso;apply nh;simp;omega
  · simp only [h,if_false]
    symm;apply Finset.sum_eq_zero;intro i _
    by_cases ha:a=w.take i
    · have hb:b≠w.drop i:=fun y=>h (by simp [ha,y])
      simp [hb]
    · simp [ha]

theorem productExact {p} (a b:Terms p) (w:List (Slot p)) :
    wordCoefficient (termMul a b) w=∑i∈Finset.range (w.length+1),
      wordCoefficient a (w.take i)*wordCoefficient b (w.drop i):=by
  classical
  induction a with
  | nil=>simp [termMul,wordCoefficient]
  | cons x a ih=>
    rw [show termMul (x::a) b=(b.map (fun y=>(x.1*y.1,x.2++y.2)))++termMul a b from rfl,
      atAppend,ih]
    have eq:wordCoefficient (b.map (fun y=>(x.1*y.1,x.2++y.2))) w=
        ∑i∈Finset.range (w.length+1),(if x.2=w.take i then x.1 else 0)*wordCoefficient b (w.drop i):=by
      clear ih
      induction b with
      | nil=>simp [wordCoefficient]
      | cons y b bh=>
        simp only [List.map_cons,wordCoefficient,List.sum_cons] at bh ⊢
        rw [show (∑ i∈Finset.range (w.length+1),(if x.2=w.take i then x.1 else 0)*
          ((if y.2=w.drop i then y.1 else 0)+(b.map fun t=>if t.2=w.drop i then t.1 else 0).sum))=
          (∑i∈Finset.range (w.length+1),(if x.2=w.take i then x.1 else 0)*(if y.2=w.drop i then y.1 else 0))+
          ∑i∈Finset.range (w.length+1),(if x.2=w.take i then x.1 else 0)*(b.map fun t=>if t.2=w.drop i then t.1 else 0).sum
          by simp_rw [mul_add];rw [Finset.sum_add_distrib]]
        rw [←bh,←concatIndicator]
    rw [eq,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    simp [wordCoefficient,add_mul]

theorem scaleExact {p} (c:ℝ) (a:Terms p) (w:List (Slot p)):
    wordCoefficient (termScale c a) w=c*wordCoefficient a w:=by
  induction a with
  | nil=>simp [wordCoefficient,termScale]
  | cons x xs ih=>
    change (if x.2=w then c*x.1 else 0)+wordCoefficient (termScale c xs) w=
      c*((if x.2=w then x.1 else 0)+wordCoefficient xs w)
    rw [ih,mul_add];by_cases e:x.2=w <;> simp [e]

theorem prodJetExact {p} (u v:Jet p) (w:List (Slot p)) (d:ℕ):
    wordCoefficient (prodJet u v d) w=∑j∈Finset.range (d+1),∑i∈Finset.range (w.length+1),
      wordCoefficient (u j) (w.take i)*wordCoefficient (v (d-j)) (w.drop i):=by
  unfold prodJet wordCoefficient
  rw [sumFlat,←List.sum_toFinset _ List.nodup_range]
  apply Finset.sum_congr (by ext x;simp)
  intro i _;exact productExact (u i) (v (d-i)) w

/-- Ordered power, splitting off the leftmost nonempty consecutive word. -/
def wordPower {p} (f:List (Slot p)→ℝ) : ℕ→List (Slot p)→ℝ
  | 0,w=>if w=[] then 1 else 0
  | k+1,w=>∑i∈Finset.range (w.length+1),
    (if 0<grade degree (w.take i) then f (w.take i) else 0)*wordPower f k (w.drop i)

private theorem gradeSplit {p} (w:List (Slot p)) (i:ℕ) :
    grade degree (w.take i)+grade degree (w.drop i)=grade degree w:=by
  rw [←show grade degree ((w.take i)++(w.drop i))=grade degree (w.take i)+grade degree (w.drop i)
       by simp [grade],List.take_append_drop]

theorem powerExact {p} (P:RowLaw p) (k d:ℕ) (w:List (Slot p)):
    wordCoefficient (jetPow (rowPlus P) k d) w=
      if grade degree w=d then wordPower (fun z=>raw P z.get) k w else 0:=by
  classical
  induction k generalizing w d with
  | zero=>
    simp only [jetPow,wordPower]
    by_cases de:d=0 <;> by_cases we:w=[] <;> simp [de,we,wordCoefficient,eq_comm,grade]
  | succ k ih=>
    rw [jetPow,prodJetExact,Finset.sum_comm]
    simp only [rowPlusExact,ih,wordPower]
    rw [show (if grade degree w=d then
       ∑i∈Finset.range (w.length+1), (if 0<grade degree (w.take i) then raw P (w.take i).get else 0)*
        wordPower (fun z=>raw P z.get) k (w.drop i) else 0)=
       ∑i∈Finset.range (w.length+1),
        (if grade degree w=d then (if 0<grade degree (w.take i) then raw P (w.take i).get else 0)*
        wordPower (fun z=>raw P z.get) k (w.drop i) else 0) by split <;> simp]
    apply Finset.sum_congr rfl;intro i _
    have sl:=gradeSplit w i
    let u:=grade degree (w.take i)
    let v:=grade degree (w.drop i)
    change (∑j∈Finset.range (d+1),(if 0<j∧u=j then raw P (w.take i).get else 0)*
      (if v=d-j then wordPower (fun z=>raw P z.get) k (w.drop i) else 0))=_
    by_cases ud:u≤d
    · rw [Finset.sum_eq_single u]
      · by_cases h:grade degree w=d
        · have e:v=d-u:=by dsimp [v,u];omega
          simp [h,e,u]
        · have ne:v≠d-u:=by dsimp [v,u] at *;omega
          simp [ne,h]
      · intro j _ ne;simp [Ne.symm ne]
      · intro ou;exact False.elim (ou (Finset.mem_range.mpr (by omega)))
    · have h:grade degree w≠d:=by dsimp [u,v] at *;omega
      rw [if_neg h];apply Finset.sum_eq_zero
      intro j hj
      have ne:u≠j:=by have l:=Finset.mem_range.mp hj;omega
      simp [ne]


theorem logRowExact {p} (P:RowLaw p) (d:ℕ) (w:List (Slot p)):
    wordCoefficient (logRow P d) w=if grade degree w=d then
      ∑j∈Finset.range d,logScale (j+1)*wordPower (fun z=>raw P z.get) (j+1) w else 0:=by
  unfold logRow wordCoefficient
  rw [sumFlat,←List.sum_toFinset _ List.nodup_range]
  change (∑j∈(List.range d).toFinset,wordCoefficient
    (termScale (((-1:ℝ)^j)/(j+1:ℕ)) (jetPow (rowPlus P) (j+1) d)) w)=_
  rw [show (List.range d).toFinset=Finset.range d by ext x;simp]
  simp_rw [scaleExact,powerExact]
  by_cases h:grade degree w=d <;> simp [h,logScale]

private theorem splitBudget (r:ℕ) :
    (∑i∈Finset.range (r+1),if i=0 then (0:ℝ) else 2^(r-i))≤2^r:=by
  have eq (n:ℕ): (∑i∈Finset.range (n+1),if i=0 then (0:ℝ) else 2^(n-i))=2^n-1:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_add_right,if_pos rfl,add_zero]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.sub_zero]
      rw [Finset.sum_range_succ'] at ih
      simp only [Nat.succ_ne_zero,if_false,Nat.add_zero,if_pos rfl,add_zero] at ih
      simp only [ite_true,add_zero] at ih ⊢
      rw [ih,pow_succ];ring
  rw [eq];linarith

/-- Coefficient bound for every power degree k with only 2^r ordered
splits. The majorant E is multiplicative along word splitting up to ≤. -/
theorem powerBound {p} (f E:List (Slot p)→ℝ) (k:ℕ) (w:List (Slot p))
    (E0:1≤E []) (nn:∀w,0≤E w) (bound:∀w,w≠[]→|f w|≤E w)
    (join:∀w i,E (w.take i)*E (w.drop i)≤E w) :
    |wordPower f k w|≤2^w.length*E w:=by
  induction k generalizing w with
  | zero=>
    by_cases we:w=[]
    · simp [wordPower,we,E0]
    · simp [wordPower,we,nn,mul_nonneg (show 0≤(2:ℝ)^w.length by positivity) (nn w)]
  | succ k ih=>
    rw [wordPower]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have form: (∑i∈Finset.range (w.length+1),(if i=0 then (0:ℝ) else 2^(w.length-i))*E w)≤2^w.length*E w:=by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (splitBudget _) (nn w)
    apply le_trans _ form
    apply Finset.sum_le_sum;intro i hi
    by_cases iz:i=0
    · simp [iz,grade]
    · rw [if_neg iz]
      by_cases d:0<grade degree (w.take i)
      · rw [if_pos d,abs_mul]
        have ne:w.take i≠[]:=fun h=>by simp [h,grade] at d
        have tot:=mul_le_mul (bound _ ne) (ih (w.drop i)) (abs_nonneg _) (nn _)
        rw [List.length_drop] at tot
        apply tot.trans
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (join w i) (by positivity)
      · rw [if_neg d,zero_mul,abs_zero]
        exact mul_nonneg (by positivity) (nn w)


/-- Lipschitz comparison of two ordered powers on any prefix-closed
and suffix-closed set of low-degree words. -/
theorem powerComparison {p} (f g E F:List (Slot p)→ℝ) (K:List (Slot p)→Prop) (k:ℕ) (w:List (Slot p))
    (hE:∀w,0≤E w) (e0:1≤E []) (hF:∀w,0≤F w)
    (split:∀w,K w→∀i,K (w.take i)∧K (w.drop i))
    (bd:∀w,K w→w≠[]→|f w|≤E w ∧ |g w|≤E w ∧ |f w-g w|≤F w)
    (joins:∀w i,E (w.take i)*E (w.drop i)≤E w ∧
      E (w.take i)*F (w.drop i)≤F w ∧ F (w.take i)*E (w.drop i)≤F w)
    (hw:K w):
    |wordPower g k w|≤2^w.length*E w ∧
    |wordPower f k w-wordPower g k w|≤2^w.length*(w.length:ℝ)*F w :=by
  induction k generalizing w with
  | zero=>
    simp only [wordPower,sub_self,abs_zero]
    constructor
    · by_cases e:w=[] <;> simp [e,e0,mul_nonneg (show 0≤(2:ℝ)^w.length by positivity) (hE w)]
    · exact mul_nonneg (by positivity) (hF w)
  | succ k ih=>
    have u (i:ℕ):=split w hw i
    have tail (i:ℕ):=ih (w.drop i) (u i).2
    have safe {C:ℝ} (nn:0≤C) :
       (∑i∈Finset.range (w.length+1),(if i=0 then (0:ℝ) else 2^(w.length-i))*C)≤2^w.length*C:=by
      rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (splitBudget _) nn
    constructor
    · rw [wordPower];apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (safe (hE w))
      apply Finset.sum_le_sum;intro i hi
      by_cases iz:i=0
      · simp [iz,grade]
      · rw [if_neg iz]
        by_cases d:0<grade degree (w.take i)
        · rw [if_pos d,abs_mul]
          have ne:w.take i≠[]:=fun h=>by simp [h,grade] at d
          have tot:=mul_le_mul (bd _ (u i).1 ne).2.1 (tail i).1 (abs_nonneg _) (hE _)
          rw [List.length_drop] at tot
          apply tot.trans;rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (joins w i).1 (by positivity)
        · rw [if_neg d,zero_mul,abs_zero];exact mul_nonneg (by positivity) (hE _)
    · rw [wordPower,wordPower,←Finset.sum_sub_distrib,mul_assoc]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (safe (mul_nonneg (by positivity) (hF w)))
      apply Finset.sum_le_sum;intro i hi
      by_cases iz:i=0
      · simp [iz,grade]
      · rw [if_neg iz]
        by_cases d:0<grade degree (w.take i)
        · rw [if_pos d,if_pos d]
          have ne:w.take i≠[]:=fun h=>by simp [h,grade] at d
          let a:=w.take i
          let b:=w.drop i
          let m:ℝ:=2^b.length
          have mn:0≤m:=by dsimp [m];positivity
          have bn:0≤(b.length:ℝ):=by positivity
          obtain ⟨fa,_,da⟩:=bd a (u i).1 ne
          obtain ⟨gb,db⟩:=tail i
          have eq:f a*wordPower f k b-g a*wordPower g k b=
            f a*(wordPower f k b-wordPower g k b)+(f a-g a)*wordPower g k b:=by ring
          change |f a*wordPower f k b-g a*wordPower g k b|≤_
          rw [eq];apply (abs_add_le _ _).trans
          rw [abs_mul,abs_mul]
          have one:=mul_le_mul fa db (abs_nonneg _) (hE _)
          have two:=mul_le_mul da gb (abs_nonneg _) (hF _)
          have t1:E a*(m*b.length*F b)≤m*b.length*F w:=by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (joins w i).2.1 (mul_nonneg mn bn)
          have t2:F a*(m*E b)≤m*F w:=by
            rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (joins w i).2.2 mn
          apply (add_le_add (one.trans t1) (two.trans t2)).trans
          have le:b.length+1≤w.length:=by
            have il:=Finset.mem_range.mp hi
            dsimp [b];rw [List.length_drop];omega
          have lr:(b.length:ℝ)+1≤w.length:=by exact_mod_cast le
          have me:m=(2:ℝ)^(w.length-i):=by simp [m,b]
          rw [←me]
          calc m*b.length*F w+m*F w=m*((b.length+1)*F w):=by ring
               _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lr (hF w)) mn
        · simp [d,mul_nonneg (show 0≤(2:ℝ)^(w.length-i) by positivity) (mul_nonneg (Nat.cast_nonneg _) (hF w))]


private theorem cutoffMeas (p:ℕ) (τ:ℝ):Measurable (cutVec (p:=p) τ):=by
  apply measurable_pi_lambda;intro i
  exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const).comp (measurable_pi_apply i)

def clippedLaw {p} (P:RowLaw p) (τ:ℝ) :RowLaw p :=P.map (cutoffMeas p τ).aemeasurable

theorem clippedRawEq {p k} (P:RowLaw p) (v:Fin k→Slot p) (τ:ℝ):
    raw (clippedLaw P τ) v=clipped P v τ:=by
  have m1 (i:Slot p):Measurable (fun x:Vec p=>feature x i):=by
    cases i <;> simp only [feature,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have mf:Measurable (mix v):=Finset.measurable_prod _ (fun i _=>m1 _)
  unfold raw clipped
  change (∫x,mix v x ∂(P:Measure (Vec p)).map (cutVec τ))/_=_
  rw [integral_map (cutoffMeas p τ).aemeasurable mf.aestronglyMeasurable]

private theorem elementaryRowBounds {p} (P:RowLaw p) (v:List (Slot p)) (hv:v≠[])
    {q τ M:ℝ} (hq:0≤q) (ht:1≤τ) (hM:0≤M) (moment:momentBound P q M):
    let b:=4*(1+M)
    let d:=grade degree v
    let f:=raw (clippedLaw P τ) v.get
    let g:=raw P v.get
    ((d:ℝ)≤q→|f|≤b^d ∧ |g|≤b^d ∧ |f-g|≤b^d*τ^((d:ℝ)-q)) ∧
    (q≤(d:ℝ)→|f|≤b^d*τ^((d:ℝ)-q)):=by
  intro b d f g
  have pos:=List.length_pos_iff.mpr hv
  letI :NeZero v.length:=⟨by omega⟩
  have K:=rowConstant pos (lengthLeDegree v) hM
  have H:=physicalRowBounds P v.get hq ht moment
  rw [fullWordDegree] at H
  dsimp only [f,g]
  rw [clippedRawEq]
  constructor
  · intro hd
    obtain ⟨a,b',c⟩:=H.1 hd
    exact ⟨b'.trans K,a.trans K,c.trans (mul_le_mul_of_nonneg_right K (rpow_nonneg (by linarith) _))⟩
  · intro hd
    exact (H.2 hd).trans (mul_le_mul_of_nonneg_right K (rpow_nonneg (by linarith) _))

private theorem scaleBound (k:ℕ): |logScale k|≤1:=by
  by_cases z:k=0
  · simp [z,logScale]
  · have h:1≤(k:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    rw [logScale,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (by linarith)]
    exact (div_le_self zero_le_one h)

private theorem sumWeighted (d:ℕ) (f:ℕ→ℝ) {C:ℝ} (h:∀j∈Finset.range d,|f j|≤C):
    |∑j∈Finset.range d, logScale (j+1)*f j|≤d*C:=by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have b:∀j∈Finset.range d,|logScale (j+1)*f j|≤C:=by
    intro j hj;rw [abs_mul];simpa using mul_le_mul (scaleBound _) (h j hj) (abs_nonneg _) zero_le_one
  exact (Finset.sum_le_sum b).trans_eq (by simp)

/-- Bound for the very logRow used by Specification.edgeJet, without any
abstract cumulant assumption, derived from the marginal moment and clipping. -/
theorem actualLogComparison {p} (P:RowLaw p) (w:List (Slot p)) {q τ M:ℝ}
    (hq:0≤q) (ht:1≤τ) (hM:0≤M) (moment:momentBound P q M):
    let d:=grade degree w
    let B:=4*(1+M)
    let C:ℝ:=d*2^w.length*B^d
    let a:=wordCoefficient (logRow (clippedLaw P τ) d) w
    let b:=wordCoefficient (logRow P d) w
    ((d:ℝ)≤q → |b|≤C ∧ |a-b|≤C*w.length*τ^((d:ℝ)-q)) ∧
    (q≤(d:ℝ) → |a|≤C*τ^((d:ℝ)-q)):=by
  intro d B C a b
  let E:=fun z:List (Slot p)=>B^(grade degree z)
  let F:=fun z:List (Slot p)=>E z*τ^((grade degree z:ℝ)-q)
  let S:=fun z:List (Slot p)=>E z*τ^(max 0 ((grade degree z:ℝ)-q))
  let K:=fun z:List (Slot p)=>(grade degree z:ℝ)≤q
  let f:=fun z:List (Slot p)=>raw (clippedLaw P τ) z.get
  let g:=fun z:List (Slot p)=>raw P z.get
  have B0:0≤B:=by dsimp [B];linarith
  have τ0:0≤τ:=by linarith
  have en (z):0≤E z:=pow_nonneg B0 _
  have fn (z):0≤F z:=mul_nonneg (en z) (rpow_nonneg τ0 _)
  have sn (z):0≤S z:=mul_nonneg (en z) (rpow_nonneg τ0 _)
  have ez:1≤E []:=by simp [E,grade]
  have s0:1≤S []:=by simp [S,E,grade,max_eq_left (neg_nonpos.mpr hq)]
  have eg (z:List (Slot p)) (i:ℕ): E (z.take i)*E (z.drop i)=E z:=by dsimp [E];rw [←pow_add,gradeSplit]
  have deg (z:List (Slot p)) (i:ℕ):
      (grade degree (z.take i):ℝ)≤grade degree z ∧ (grade degree (z.drop i):ℝ)≤grade degree z:=by
    have h:=gradeSplit z i
    constructor <;> exact_mod_cast (by omega)
  have join (z:List (Slot p)) (i:ℕ):E (z.take i)*E (z.drop i)≤E z ∧
      E (z.take i)*F (z.drop i)≤F z ∧ F (z.take i)*E (z.drop i)≤F z:=by
    refine ⟨(eg _ _).le,?_,?_⟩
    · dsimp only [F]
      rw [←mul_assoc,eg]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht (sub_le_sub_right (deg z i).2 q)) (en z)
    · dsimp only [F]
      rw [mul_right_comm,eg]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht (sub_le_sub_right (deg z i).1 q)) (en z)
  have split (z:List (Slot p)) (hz:K z) (i:ℕ):K (z.take i)∧K (z.drop i):=
    ⟨(deg z i).1.trans hz,(deg z i).2.trans hz⟩
  have bound (z:List (Slot p)) (hz:K z) (ne:z≠[]):|f z|≤E z ∧ |g z|≤E z ∧ |f z-g z|≤F z:=
    (elementaryRowBounds P z ne hq ht hM moment).1 hz
  have sc (z:List (Slot p)) (i:ℕ): S (z.take i)*S (z.drop i)≤S z:=by
    let L:List (List (Slot p)):=[z.take i,z.drop i]
    have h:=clippedProduct B0 ht hq S (grade degree) L (fun z _=>(abs_of_nonneg (sn z)).le)
    have ge:grade (grade degree) L=grade degree z:=by change grade degree (z.take i)+(grade degree (z.drop i)+0)=_;rw [add_zero,gradeSplit]
    rw [ge] at h
    simpa [L,abs_mul,abs_of_nonneg (sn _)] using h
  have sb (z:List (Slot p)) (ne:z≠[]): |f z|≤S z:=by
    have h:=elementaryRowBounds P z ne hq ht hM moment
    rcases le_total (grade degree z:ℝ) q with l|r
    · simpa [S,max_eq_left (sub_nonpos.mpr l)] using (h.1 l).1
    · simpa [S,F,max_eq_right (sub_nonneg.mpr r)] using h.2 r
  have ae:a=∑j∈Finset.range d,logScale (j+1)*wordPower f (j+1) w:=by
    dsimp only [a,f];rw [logRowExact,if_pos rfl]
  have be:b=∑j∈Finset.range d,logScale (j+1)*wordPower g (j+1) w:=by
    dsimp only [b,g];rw [logRowExact,if_pos rfl]
  constructor
  · intro ld
    have h (k:ℕ):=powerComparison f g E F K k w en ez fn split bound join ld
    constructor
    · rw [be];exact (sumWeighted d _ (fun j _=>(h (j+1)).1)).trans_eq (by dsimp [C,E,d];ring)
    · rw [ae,be,←Finset.sum_sub_distrib]
      simp_rw [←mul_sub]
      exact (sumWeighted d _ (fun j _=>(h (j+1)).2)).trans_eq (by dsimp [C,F,E,d];ring)
  · intro hd
    rw [ae]
    have v:=sumWeighted d (fun j=>wordPower f (j+1) w) (fun j _=>powerBound f S (j+1) w s0 sn sb sc)
    apply v.trans_eq
    dsimp only [S,E,C]
    rw [max_eq_right (sub_nonneg.mpr hd)];ring

end SelfNormalized.RowCoefficient
