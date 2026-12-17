import Bridge
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments MeasureTheory Real
open scoped BigOperators

def cw {p} (P:RowLaw p) (w:List (Slot p)):ℝ:=wordCoefficient (logRow P (grade degree w)) w
def genuine {p} (P:RowLaw p) (s:ℕ) (w:List (Slot p)):ℝ:=
  if 3≤grade degree w ∧ grade degree w≤s+1 then cw P w else 0

theorem correctionExact {p} (P:RowLaw p) (s j:ℕ) (w:List (Slot p)):
    wordCoefficient (cumulantCorrection P s j) w=
      if grade degree w=j+2 then genuine P s w else 0:=by
  classical
  unfold cumulantCorrection genuine cw
  by_cases h:grade degree w=j+2
  · rw [if_pos h];rw [h]
    by_cases k:0<j ∧ j<s
    · have e:3≤j+2∧j+2≤s+1:=by omega
      rw [if_pos k,if_pos e]
    · have e:¬(3≤j+2∧j+2≤s+1):=by omega
      rw [if_neg k,if_neg e];rfl
  · rw [if_neg h];split
    · rw [logRowExact,if_neg h]
    · rfl

theorem gradeCut {p} (w:List (Slot p)) (i:ℕ) :
    grade degree (w.take i)+grade degree (w.drop i)=grade degree w:=by
  rw [←show grade degree ((w.take i)++(w.drop i))=grade degree (w.take i)+grade degree (w.drop i)
    by simp [grade],List.take_append_drop]

theorem correctionPowerExact {p} (P:RowLaw p) (s k j:ℕ) (w:List (Slot p)):
    wordCoefficient (jetPow (cumulantCorrection P s) k j) w=
      if grade degree w=j+2*k then wordPower (genuine P s) k w else 0:=by
  classical
  induction k generalizing w j with
  | zero=>
    by_cases jd:j=0 <;> by_cases e:w=[] <;> simp [jetPow,wordPower,wordCoefficient,jd,e,eq_comm,grade]
  | succ k ih=>
    rw [jetPow,prodJetExact,Finset.sum_comm]
    simp only [correctionExact,ih,wordPower]
    rw [show (if grade degree w=j+2*(k+1) then
      ∑i∈Finset.range (w.length+1), (if 0<grade degree (w.take i) then genuine P s (w.take i) else 0)*
        wordPower (genuine P s) k (w.drop i) else 0)=
       ∑i∈Finset.range (w.length+1),
        (if grade degree w=j+2*(k+1) then (if 0<grade degree (w.take i) then genuine P s (w.take i) else 0)*
        wordPower (genuine P s) k (w.drop i) else 0) by split <;>simp]
    apply Finset.sum_congr rfl;intro i _
    let u:=grade degree (w.take i)
    let v:=grade degree (w.drop i)
    have e:u+v=grade degree w:=gradeCut w i
    by_cases ug:3≤u
    · have up:0<u:=by omega
      change (∑x∈Finset.range (j+1),(if u=x+2 then genuine P s (w.take i) else 0)*
        (if v=j-x+2*k then wordPower (genuine P s) k (w.drop i) else 0))=_
      rw [if_pos up]
      by_cases uj:u-2≤j
      · rw [Finset.sum_eq_single (u-2)]
        · have y:u=u-2+2:=by omega
          rw [if_pos y]
          by_cases d:grade degree w=j+2*(k+1)
          · rw [if_pos d,if_pos (show v=j-(u-2)+2*k by omega)]
          · rw [if_neg d,if_neg (show v≠j-(u-2)+2*k by omega),mul_zero]
        · intro x _ ne;simp [show u≠x+2 by omega]
        · intro h;exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · have z:wordPower (genuine P s) k (w.drop i)=0 ∨ grade degree w≠j+2*(k+1):=by
          by_cases b:grade degree w=j+2*(k+1)
          · left
            have g:v<2*k:=by omega
            -- No product of k genuine factors can have weight below 2k.
            clear ih
            suffices low:∀(k:ℕ) (z:List (Slot p)),grade degree z<2*k→wordPower (genuine P s) k z=0 from low _ _ g
            intro t;induction t with
            | zero=>omega
            | succ t inner=>
              intro z hz;rw [wordPower];apply Finset.sum_eq_zero;intro l _
              by_cases a:3≤grade degree (z.take l)
              · have x:=gradeCut z l
                rw [inner _ (by omega),mul_zero]
              · simp [genuine,a]
          · exact Or.inr b
        have nil:(∑x∈Finset.range (j+1),(if u=x+2 then genuine P s (w.take i) else 0)*
            (if v=j-x+2*k then wordPower (genuine P s) k (w.drop i) else 0))=0:=by
          apply Finset.sum_eq_zero;intro x hx
          have mx:=Finset.mem_range.mp hx
          simp [show u≠x+2 by omega]
        rw [nil];rcases z with z|z <;> simp [z]
    · have ge:genuine P s (w.take i)=0:=by simp [genuine,show ¬3≤grade degree (w.take i) from ug]
      simp [ge]

private theorem mapFlatSum {α β:Type*} (L:List α) (f:α→List β) (g:β→ℝ) :
    ((L.flatMap f).map g).sum=(L.map fun x=>((f x).map g).sum).sum:=by
  induction L with
  | nil=>simp
  | cons x xs ih=>simp [ih]

/-- The literal edgeJet includes exactly the products whose accumulated
physical degree minus twice their number of factors equals the edge order. -/
theorem edgeJetWord {p} (P:RowLaw p) (s j:ℕ) (w:List (Slot p)):
    wordCoefficient (edgeJet P s j) w=
     ∑k∈Finset.range (j+1),(k.factorial:ℝ)⁻¹*
       (if grade degree w=j+2*k then wordPower (genuine P s) k w else 0):=by
  unfold edgeJet wordCoefficient
  rw [mapFlatSum,←List.sum_toFinset _ List.nodup_range]
  apply Finset.sum_congr (by ext x;simp)
  intro k _
  rw [←correctionPowerExact]
  exact scaleExact _ _ _


def gaussianWord {p} (P:RowLaw p) : List (Slot p)→ℝ
  | [.inl i,.inl j]=>correl P i j/2
  | _=>0

private theorem centeredSingle {p} (P:RowLaw p) (std:standardRows P) (j:Slot p):
    raw P [j].get=0:=by
  cases j with
  | inl i=> simpa [raw,OperatorCylinder.mix,Fin.prod_univ_succ,feature] using (std i).1
  | inr i=>
    have e:(∫x:Vec p,x i^2 ∂(P:Measure (Vec p)))=1:=by simpa [correl,pow_two] using (std i).2
    have it:Integrable (fun x:Vec p=>x i^2) (P:Measure (Vec p)):=by
      by_contra h;rw [integral_undef h] at e;norm_num at e
    simp [raw,OperatorCylinder.mix,Fin.prod_univ_succ,feature,integral_sub it (integrable_const _),e]

private theorem pairMoment {p} (P:RowLaw p) (i j:Fin p):
    raw P ([Sum.inl i, Sum.inl j]:List (Slot p)).get=correl P i j/2:=by
  simp [raw,OperatorCylinder.mix,Fin.prod_univ_succ,feature,correl,Nat.factorial]

theorem gaussianCancellation {p} (P:RowLaw p) (std:standardRows P) (w:List (Slot p))
    (two:grade degree w≤2): cw P w=gaussianWord P w:=by
  have len: w.length≤2:=(lengthLeDegree w).trans two
  cases w with
  | nil=>simp [cw,logRowExact,gaussianWord,grade]
  | cons a v=>
    cases v with
    | nil=>
      cases a with
      | inl i=>simp [cw,logRowExact,grade,degree,gaussianWord,wordPower,Finset.sum_range_succ,logScale,centeredSingle P std]
      | inr i=>simp [cw,logRowExact,grade,degree,gaussianWord,wordPower,Finset.sum_range_succ,logScale,centeredSingle P std]
    | cons b v=>
      have vn:v=[]:=by cases v with | nil=>rfl | cons z zs=>simp at len
      subst v
      cases a <;> cases b <;> simp [grade,degree] at two
      rename_i i j
      simp [cw,logRowExact,grade,degree,gaussianWord,wordPower,Finset.sum_range_succ,logScale,centeredSingle P std,pairMoment]

private theorem gaussianVanish {p} (P:RowLaw p) (w:List (Slot p)) (hd:2<grade degree w):
    gaussianWord P w=0:=by
  unfold gaussianWord;split
  · rename_i i j;norm_num [grade,degree] at hd
  · rfl

/-- Outer exponential of a finite word jet, with all original factorials. A
truncation in physical degree evaluates this independently at each word. -/
def wordExp {p} (f:List (Slot p)→ℝ) (m:ℕ) (w:List (Slot p)):ℝ:=
  ∑k∈Finset.range (m+1),(k.factorial:ℝ)⁻¹*wordPower f k w

def scaled {p} (a h:ℝ) (f:List (Slot p)→ℝ) (w:List (Slot p)):ℝ:=
  a*h^(grade degree w)*f w

theorem powerScaled {p} (f:List (Slot p)→ℝ) (a h:ℝ) (k:ℕ) (w:List (Slot p)):
    wordPower (scaled a h f) k w=a^k*h^(grade degree w)*wordPower f k w:=by
  induction k generalizing w with
  | zero=>by_cases e:w=[] <;> simp [wordPower,e,grade]
  | succ k ih=>
    rw [wordPower,wordPower,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    by_cases e:0<grade degree (w.take i)
    · rw [if_pos e,if_pos e,ih,scaled,pow_succ,←gradeCut w i,pow_add]
      ring
    · simp [e]

/-- Abstract exponential perturbation with an error scale v spent just once.
Every upper bound used here is on the literal word; no ambient-coordinate
sums enter. The right side has no dependence on the degree cap m. -/
theorem exponentialDifference {p} (f g:List (Slot p)→ℝ) (t v:ℝ) (mt:0≤t) (mv:0≤v)
    (good:∀w,w≠[]→|f w|≤t^(grade degree w) ∧ |g w|≤t^(grade degree w) ∧
        |f w-g w|≤v*t^(grade degree w)) (m:ℕ) (w:List (Slot p)):
    |wordExp f m w-wordExp g m w|≤exp 1*2^w.length*w.length*v*t^(grade degree w):=by
  let E:=fun z:List (Slot p)=>t^(grade degree z)
  let F:=fun z:List (Slot p)=>v*E z
  have en (z):0≤E z:=pow_nonneg mt _
  have fn (z):0≤F z:=mul_nonneg mv (en z)
  have j (z:List (Slot p)) (i:ℕ):E (z.take i)*E (z.drop i)=E z:=by
    dsimp [E];rw [←pow_add,gradeCut]
  have p (k:ℕ):=powerComparison f g E F (fun _=>True) k w en (by simp [E,grade]) fn
    (fun _ _ _=>⟨trivial,trivial⟩) (fun z _ n=>good z n) (fun z i=>by
      have jo:=j z i
      refine ⟨jo.le,?_,?_⟩ <;> dsimp only [F]
      · rw [mul_left_comm,jo]
      · rw [mul_assoc,jo]) trivial
  have sumFac:(∑k∈Finset.range (m+1),((k.factorial:ℝ)⁻¹))≤exp 1:=by
    have ep:=Real.sum_le_exp_of_nonneg (show (0:ℝ)≤1 by norm_num) (m+1)
    simpa [one_div] using ep
  unfold wordExp
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp_rw [←mul_sub,abs_mul]
  have b:=Finset.sum_le_sum (s:=Finset.range (m+1)) (fun k _=>mul_le_mul_of_nonneg_left (p k).2 (abs_nonneg ((k.factorial:ℝ)⁻¹)))
  apply b.trans
  have ai (k:ℕ): |((k.factorial:ℝ)⁻¹)|=(k.factorial:ℝ)⁻¹:=abs_of_nonneg (by positivity)
  simp only [ai,←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right sumFac (mul_nonneg (by positivity : 0≤(2:ℝ)^w.length*(w.length:ℝ)) (fn w))).trans_eq (by dsimp [E,F];ring)


private theorem fixedWordCost {r d:ℕ} {B:ℝ} (rle:r≤d) (lb:0≤B):
    (d:ℝ)*2^r*B^d≤(8*B)^d ∧ (d:ℝ)*2^r*B^d*r≤(8*B)^d:=by
  have dn: (d:ℝ)≤2^d:=by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  have rn: (r:ℝ)≤2^d:=(Nat.cast_le.mpr rle).trans dn
  have powr: (2:ℝ)^r≤2^d:=pow_le_pow_right₀ (by norm_num) rle
  have a:=mul_le_mul dn powr (by positivity) (by positivity)
  have b:=mul_le_mul a rn (by positivity) (by positivity)
  have base:(1:ℝ)≤2^d:=one_le_pow₀ (by norm_num)
  have a':(d:ℝ)*2^r≤2^d*2^d*2^d:=
    a.trans (le_mul_of_one_le_right (by positivity) base)
  have eq: (2:ℝ)^d*2^d*2^d*B^d=(8*B)^d:=by rw [←mul_pow,←mul_pow,←mul_pow];norm_num
  constructor
  · exact (mul_le_mul_of_nonneg_right a' (pow_nonneg lb _)).trans_eq eq
  · rw [mul_right_comm];exact (mul_le_mul_of_nonneg_right b (pow_nonneg lb _)).trans_eq eq

def remainderLog {p} (P Q:RowLaw p) (w:List (Slot p)):ℝ :=cw Q w-gaussianWord P w

/-- Weighted single cumulant from the true and clipped experiments. The
bounds are explicit at every physical degree, including degrees one/two. -/
theorem logResidual {p} (P:RowLaw p) (std:standardRows P) (s n:ℕ) {q τ M H:ℝ}
    (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (ht:1≤τ) (hM:0≤M) (hp:0≤H) (mom:momentBound P q M)
    (ss:1≤s) (nBound:(n:ℝ)≤τ^3) (w:List (Slot p)):
    let B:=32*(1+M)
    let v:=(n:ℝ)*τ^(-q)
    let t:=B*(τ*H)
    let f:=scaled n H (remainderLog P (clippedLaw P τ))
    let g:=scaled n H (genuine P s)
    |g w|≤t^(grade degree w) ∧ |f w-g w|≤v*t^(grade degree w):=by
  intro B v t f g
  let d:=grade degree w
  let C:=d*(2:ℝ)^w.length*(4*(1+M))^d
  have b0:0≤B:=by dsimp [B];linarith
  have τ0:0<τ:=by linarith
  have d0:0≤(s+1:ℕ):=Nat.zero_le _
  have q0:0≤q:=(Nat.cast_nonneg _).trans lo
  obtain ⟨U,V⟩:=actualLogComparison P w q0 ht hM mom
  have cost:C≤B^d ∧ C*w.length≤B^d:=by
    simpa [B,C,d,show (8:ℝ)* (4*(1+M))=32*(1+M) by ring] using
      fixedWordCost (lengthLeDegree w) (show 0≤4*(1+M) by linarith)
  have errEq:(n:ℝ)*H^d*(B^d*τ^((d:ℝ)-q))=v*t^d:=by
    change (n:ℝ)*H^d*(B^d*τ^((d:ℝ)-q))=(n*τ^(-q))*(B*(τ*H))^d
    rw [sub_eq_add_neg,rpow_add τ0,rpow_natCast,mul_pow B (τ*H),mul_pow τ H];ring
  have T: (n:ℝ)*H^d≥0:=by positivity
  have tp:0≤t^d:=pow_nonneg (mul_nonneg b0 (mul_nonneg τ0.le hp)) _
  have ns (three:3≤d): (n:ℝ)*H^d*B^d≤t^d:=by
    have nτ:=nBound.trans (pow_le_pow_right₀ ht three)
    change (n:ℝ)*H^d*B^d≤(B*(τ*H))^d
    rw [mul_pow B (τ*H),mul_pow τ H]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nτ (pow_nonneg hp _)) (pow_nonneg b0 _)).trans_eq (by ring)
  have choose {z:ℝ} (hz:|z|≤B^d*τ^((d:ℝ)-q)): |(n:ℝ)*H^d*z|≤v*t^d:=by
    rw [abs_mul,abs_of_nonneg T]
    exact (mul_le_mul_of_nonneg_left hz T).trans_eq errEq
  change |(n:ℝ)*H^d*genuine P s w|≤_ ∧
    |(n:ℝ)*H^d*remainderLog P (clippedLaw P τ) w-(n:ℝ)*H^d*genuine P s w|≤_
  rw [←mul_sub]
  by_cases low:d≤s+1
  · have u:=U ((Nat.cast_le.mpr low).trans lo)
    have zb:cw P w-gaussianWord P w=genuine P s w:=by
      by_cases three:3≤d
      · rw [gaussianVanish P w (by omega),sub_zero,genuine,if_pos ⟨three,low⟩]
      · rw [gaussianCancellation P std w (by omega),sub_self,genuine,if_neg (by omega)]
    have E:remainderLog P (clippedLaw P τ) w-genuine P s w=cw (clippedLaw P τ) w-cw P w:=by
      rw [remainderLog,←zb];ring
    constructor
    · by_cases three:3≤d
      · rw [genuine,if_pos ⟨three,low⟩,abs_mul,abs_of_nonneg T]
        exact (mul_le_mul_of_nonneg_left (u.1.trans cost.1) T).trans (ns three)
      · rw [genuine,if_neg (by omega),mul_zero,abs_zero];exact tp
    · rw [E];apply choose
      exact u.2.trans (mul_le_mul_of_nonneg_right cost.2 (rpow_nonneg τ0.le _))
  · have hh:q≤(d:ℝ):=hi.trans (by exact_mod_cast (show s+2≤d by omega))
    have gz:genuine P s w=0:=by simp [genuine,show ¬grade degree w≤s+1 from low]
    rw [gz,mul_zero,abs_zero,sub_zero,remainderLog,gaussianVanish P w (by omega),sub_zero]
    exact ⟨tp,choose ((V hh).trans (mul_le_mul_of_nonneg_right cost.1 (rpow_nonneg τ0.le _)))⟩

/-- Uniform cutoff error of the entire Gaussian-subtracted exponential,
for every degree m and word w. No hypothesis about cumulants is assumed. -/
theorem actualOuterDifference {p} (P:RowLaw p) (std:standardRows P) (s n m:ℕ) {q τ M H:ℝ}
    (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (ht:1≤τ) (hM:0≤M) (hp:0≤H) (mom:momentBound P q M)
    (ss:1≤s) (nBound:(n:ℝ)≤τ^3) (small:(n:ℝ)*τ^(-q)≤1) (w:List (Slot p)):
    let t:=(32*(1+M))*(τ*H)
    let v:=(n:ℝ)*τ^(-q)
    let f:=scaled n H (remainderLog P (clippedLaw P τ))
    let g:=scaled n H (genuine P s)
    |wordExp f m w-wordExp g m w|≤exp 1*2^w.length*w.length*v*(2*t)^(grade degree w):=by
  intro t v f g
  have t0:0≤t:=by dsimp [t];positivity
  have v0:0≤v:=mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _)
  apply exponentialDifference f g (2*t) v (by positivity) v0
  intro z ne
  let d:=grade degree z
  have dz:0<d:=by
    have lt:=List.length_pos_iff.mpr ne;have le:=lengthLeDegree z;dsimp [d];omega
  have a:t^d≤(2*t)^d:=pow_le_pow_left₀ t0 (by linarith) d
  have b:2*t^d≤(2*t)^d:=by
    rw [mul_pow (2:ℝ) t]
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) dz) (pow_nonneg t0 _)
  obtain ⟨h,k⟩:=logResidual P std s n lo hi ht hM hp mom ss nBound z
  change |g z|≤t^d at h;change |f z-g z|≤v*t^d at k
  have k':=k.trans (by simpa using mul_le_mul_of_nonneg_right small (pow_nonneg t0 d))
  have F:=abs_add_le (f z-g z) (g z)
  rw [sub_add_cancel] at F
  exact ⟨F.trans ((add_le_add k' h).trans ((by ring_nf : t^d+t^d = 2*t^d).le.trans b)),h.trans a,
    k.trans (mul_le_mul_of_nonneg_left a v0)⟩

end SelfNormalized.RowCoefficient
