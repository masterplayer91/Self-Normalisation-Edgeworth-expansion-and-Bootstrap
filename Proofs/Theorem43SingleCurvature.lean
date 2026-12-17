import Theorem43SingleEven

/-!
# Curvature and separated crossings for the ordinary single wild bootstrap

At deterministic central radii the replacement of the observed maximum by
its tangent costs C D³/n. The same bound controls the probability of a
straddle with two random endpoints based on the sum of transform errors
and the fraction of discarded columns. The final signed expansion uses
the actual resampling CDF. Its remainder is controlled at the rate of
the fourth-moment Edgeworth expansion. It retains a difference of two
separated crossing probabilities. A uniform estimate for that difference
is still needed to prove the requested coverage rate.
-/

/-! ## 1. Observable straddles -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)



/-- A column exceeds the lower nonlinear cutoff while its tangent accepts
at the upper cutoff. Both endpoints may depend on the entire sample. -/
def Face {n p : ℕ} (x : Rows n p) (j : Fin p) (s w : ℝ) : Prop :=
  s - column x j ≤ w ∧ tangentColumn (s+w) j x ≤ s+w

def Hit {n p : ℕ} (x : Rows n p) (s w : ℝ) : Prop := ∃ j, Face x j s w

theorem Face.meas {Ω : Type} [MeasurableSpace Ω] {n p : ℕ} {f : Ω → Rows n p}
    (j : Fin p) {s : ℝ} {w : Ω → ℝ} (fm : Measurable f) (wm : Measurable w) :
    MeasurableSet {x | Face (f x) j s (w x)} := by
  have cm : Measurable (fun x => column (f x) j) :=
    (show Measurable (fun y : Rows n p => column y j) by unfold column; fun_prop).comp fm
  have tm : Measurable (fun x => tangentColumn (s+w x) j (f x)) := by
    unfold tangentColumn coordinateEmpiricalSquare; fun_prop
  exact (measurableSet_le (measurable_const.sub cm) wm).inter (measurableSet_le tm (measurable_const.add wm))

theorem Face.mono {n p : ℕ} {x : Rows n p} {j : Fin p} {s w v : ℝ}
    (h : Face x j s w) (le : w ≤ v) : Face x j s v := by
  have q : 0 ≤ coordinateEmpiricalSquare j x := by unfold coordinateEmpiricalSquare; positivity
  refine ⟨h.1.trans le, ?_⟩
  have ht := h.2
  unfold tangentColumn at ht ⊢
  nlinarith only [ht, le, mul_nonneg (sub_nonneg.mpr le) q]

theorem split_face {k m n p:ℕ} [NeZero n] (sizes:n=k+m)
    (x:Rows k p) (y:Rows m p) (j:Fin p) {s w₁ w₂ d:ℝ}
    (wn:0≤w₁+w₂) (cap:w₁+w₂≤d) (close:Face (Fin.append x y) j s (w₁+w₂)):
    let b:=s/(2*sqrt n)
    let v₁:=3*w₁+2*(|s|+d)*(squareHalf n j x)^2
    let v₂:=3*w₂+2*(|s|+d)*(squareHalf n j y)^2
    |tangentHalf n b j x+tangentHalf n b j y-s|≤v₁ ∨
    |tangentHalf n b j x+tangentHalf n b j y-s|≤v₂:=by
  intro b v₁ v₂
  let e:=(∑i,(x i j)^2)+(∑i,(y i j)^2)
  let S:=(∑i,x i j)+(∑i,y i j)
  let Q:=e/n
  let a:=squareHalf n j x
  let c:=squareHalf n j y
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have en:0≤e:=add_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg _) (Finset.sum_nonneg fun i _=>sq_nonneg _)
  have qp:0≤Q:=div_nonneg en np.le
  have d0:0≤d:=wn.trans cap
  have N:(n:ℝ)=k+m:=by exact_mod_cast sizes
  have sqsum:Q-1=a+c:=by
    simp only [a,c,squareHalf,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Q,e]
    field_simp [np.ne'];linarith only [N]
  have sums:column (Fin.append x y) j=S/sqrt e:=by
    simp only [column,Fin.sum_univ_add,Fin.append_left,Fin.append_right,S,e]
  have raw:column (Fin.append x y) j*sqrt Q=S/sqrt n:=by
    rw [sums,show sqrt Q=sqrt e/sqrt n from Real.sqrt_div en _]
    rcases eq_or_lt_of_le en with ez|ep
    · have f(i:Fin k):x i j=0:=by
        have a:(x i j)^2≤(∑i,(x i j)^2):=Finset.single_le_sum (f:=fun i=>(x i j)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i)
        have b:0≤∑i,(y i j)^2:=Finset.sum_nonneg fun i _=>sq_nonneg _
        dsimp only [e] at ez;nlinarith only [a,b,ez,sq_nonneg (x i j)]
      have g(i:Fin m):y i j=0:=by
        have a:(y i j)^2≤(∑i,(y i j)^2):=Finset.single_le_sum (f:=fun i=>(y i j)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i)
        have b:0≤∑i,(x i j)^2:=Finset.sum_nonneg fun i _=>sq_nonneg _
        dsimp only [e] at ez;nlinarith only [a,b,ez,sq_nonneg (y i j)]
      simp [S,f,g]
    · field_simp [(sqrt_pos.mpr ep).ne',(sqrt_pos.mpr np).ne']
  have coef:b/sqrt n=(s/2)/(n:ℝ):=by dsimp only [b];rw [div_div,div_div,mul_assoc,←sq,sq_sqrt np.le]
  have one {l:ℕ} (z:Rows l p):tangentHalf n b j z=(∑i,z i j)/sqrt n-s/2*squareHalf n j z:=by
    dsimp only [tangentHalf,tangentValue,squareHalf]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,sub_div]
    have sc:=congrArg (fun t:ℝ=>t*(∑i,((z i j)^2-1))) coef
    apply congrArg (fun t:ℝ=>(∑i,z i j)/sqrt n-t)
    convert sc using 1 <;> ring
  have tan:tangentHalf n b j x+tangentHalf n b j y=S/sqrt n-s/2*(Q-1):=by
    rw [one,one,sqsum];dsimp only [S,a,c];ring
  let r:=sqrt Q
  have rn:0≤r:=sqrt_nonneg _
  have r2:r^2=Q:=sq_sqrt qp
  have quad:(r-1)^2≤2*(a^2+c^2):=by
    have prop:=mul_nonneg (sq_nonneg (r-1)) (show 0≤Q+2*r by positivity)
    have diff:(r-1)^2≤(Q-1)^2:=by nlinarith only [prop,r2,congrArg (fun z:ℝ=>z^2) r2,congrArg (fun z:ℝ=>r*z) r2]
    rw [sqsum] at diff;nlinarith only [diff,sq_nonneg (a-c)]
  have formula:tangentHalf n b j x+tangentHalf n b j y-s=
      (column (Fin.append x y) j-s)*r-s/2*(r-1)^2:=by
    calc _ = S/sqrt n-s/2*(Q-1)-s:=by rw [tan]
         _ = column (Fin.append x y) j*r-s/2*(r^2-1)-s:=by rw [r2];rw [show column (Fin.append x y) j*r=S/sqrt n from raw]
         _ = _:=by ring
  have lc := mul_le_mul_of_nonneg_right close.1 rn
  have tc := close.2
  have qr : coordinateEmpiricalSquare j (Fin.append x y) = Q := by
    simp only [coordinateEmpiricalSquare,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Q,e]
    rw [← sizes]
  unfold tangentColumn at tc
  rw [qr, Fin.sum_univ_add, ← sizes] at tc
  simp only [Fin.append_left,Fin.append_right] at tc
  change S/sqrt n-(s+(w₁+w₂))/2*(Q-1) ≤ _ at tc
  have ub:w₁+w₂ + (w₁+w₂)*(r-1)≤3/2*(w₁+w₂)+d/2*(r-1)^2:=by
    have rlow:=mul_nonneg wn (sq_nonneg (r-2))
    have cap2:=mul_le_mul_of_nonneg_right cap (sq_nonneg (r-1))
    nlinarith only [rlow,cap2]
  have endcap:=mul_le_mul_of_nonneg_left quad (show 0≤(d+|s|)/2 by positivity)
  have feasible: |tangentHalf n b j x+tangentHalf n b j y-s|≤
      3/2*(w₁+w₂)+(d+|s|)*(a^2+c^2):=by
    apply abs_le.mpr
    constructor
    · rw [formula]
      nlinarith only [lc,ub,endcap,mul_le_mul_of_nonneg_right (le_abs_self s) (sq_nonneg (r-1))]
    · rw [tan]
      have v := mul_nonneg wn (sq_nonneg (Q-3/2))
      have v' := mul_le_mul_of_nonneg_right cap (sq_nonneg (Q-1))
      have v'' : (Q-1)^2 ≤ 2*(a^2+c^2) := by rw [sqsum]; nlinarith only [sq_nonneg (a-c)]
      nlinarith only [tc,wn,v,v',mul_le_mul_of_nonneg_left v'' d0,mul_nonneg (abs_nonneg s) (add_nonneg (sq_nonneg a) (sq_nonneg c))]
  by_cases h1:|tangentHalf n b j x+tangentHalf n b j y-s|≤v₁
  · exact Or.inl h1
  · apply Or.inr;dsimp only [v₁,v₂,a,c] at *;push_neg at h1;nlinarith only [feasible,h1]

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 2. Integrating over complementary groups of rows -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


theorem joined_tilt {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n]
    (sizes:n=k+m) (bal₁:n≤3*k) (bal₂:n≤3*m)
    (P:ProbabilityMeasure (Vec p)) {M κ K L a hi:ℝ}
    (data:dataClass P M κ K) (ℓ j:Fin p) (hp:0≤hi) (acap:|a| *hi≤L)
    {s d u γ c:ℝ} (dn:0≤d) (cp:0<c) (ac:Intervals L u γ c) (gap:projectedGap P 1 u γ)
    (w₁:Rows k p→ℝ) (w₂:Rows m p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x):
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₂:=(sample P m).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let scatter:=6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a| *((M+2)/2))^2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    (μ₁.prod μ₂).real {z| Face (Fin.append z.1 z.2) j s (w₁ z.1+w₂ z.2) ∧ w₁ z.1+w₂ z.2≤d}≤
      c*(3*((∫x,w₁ x ∂μ₁)+(∫y,w₂ y ∂μ₂))+4*(|s|+d)*scatter+6/n):=by
  intro μ₁ μ₂ scatter h₁ h₂
  let g:=fun x:Vec p=>a*cut hi (x ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(x:Vec p):|g x|≤L:=by unfold g;rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap
  let Q:=rowTilt P g gm cap
  have law(i:ℕ):(sample P i).tilted (fun x=>∑l,a*cut hi (x l ℓ))=sample Q i:=sample_tilt_eq P g gm cap _
  let b:=s/(2*sqrt n)
  let ε:ℝ:=3/n
  let v {i:ℕ} (w:Rows i p→ℝ) (x:Rows i p):=3*w x+2*(|s|+d)*(squareHalf n j x)^2
  let E {i l:ℕ} (w:Rows i p→ℝ):Set (Rows i p×Rows l p):=
      {z| |tangentHalf n b j z.1+tangentHalf n b j z.2-s|≤v w z.1}
  have cn:=cp.le
  have price {i l:ℕ} [NeZero i] (sm:i≤n) (big:n≤3*i) (ol:n≤3*l)
      (w:Rows i p→ℝ) (wm:Measurable w) (wi:Integrable w (sample Q i)) (wn:∀x,0≤w x):
      ((sample Q i).prod (sample Q l)).real (E (l:=l) w)≤c*(3*(∫x,w x ∂sample Q i)+2*(|s|+d)*scatter+ε):=by
    have sq:=first_half_scatter (n:=n) P data hp acap ℓ j sm big
    change Integrable (fun x=>(squareHalf n j x)^2) ((sample P i).tilted _) ∧ _ at sq
    rw [law i] at sq
    have vm:Measurable (v w):=by unfold v squareHalf;fun_prop
    have vi:Integrable (v w) (sample Q i):=(wi.const_mul _).add (sq.1.const_mul _)
    have vn(x):0≤v w x:=add_nonneg (mul_nonneg (by norm_num) (wn _)) (mul_nonneg (by positivity) (sq_nonneg _))
    have zm:Measurable (fun x:Rows i p=>s-tangentHalf n b j x):=by unfold tangentHalf tangentValue;fun_prop
    have q:=ac (m:=l) (sample Q i) P j g gm cap gap ol b (fun x=>s-tangentHalf n b j x) (v w) zm vm vi vn
    have id(z:Rows i p×Rows l p):genericHalf n b (fun u=>u j) z.2-(s-tangentHalf n b j z.1)=
         tangentHalf n b j z.1+tangentHalf n b j z.2-s:=by change _ -(_-_) =_;change tangentHalf n b j z.2-(_-_) =_;ring
    change ((sample Q i).prod (sample Q l)).real {z | |genericHalf n b (fun u:Vec p=>u j) z.2-(s-tangentHalf n b j z.1)|≤v w z.1}≤c*((∫x,v w x ∂sample Q i)+ε) at q
    simp_rw [id] at q
    change ((sample Q i).prod (sample Q l)).real (E w)≤c*((∫x,v w x ∂sample Q i)+ε) at q
    apply q.trans (mul_le_mul_of_nonneg_left (add_le_add_right _ _) cn)
    change (∫x,3*w x+2*(|s|+d)*(squareHalf n j x)^2 ∂sample Q i)≤_
    rw [integral_add (wi.const_mul 3) (sq.1.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left sq.2 (by positivity)) _
  have f₁:μ₁=sample Q k:=law k
  have f₂:μ₂=sample Q m:=law m
  rw [f₁] at h₁ ⊢;rw [f₂] at h₂ ⊢
  have e₁:=price (l:=m) (show k≤n by omega) bal₁ bal₂ w₁ wm₁ h₁ wn₁
  have e₂:=price (l:=k) (show m≤n by omega) bal₂ bal₁ w₂ wm₂ h₂ wn₂
  have eM:MeasurableSet (E (l:=k) w₂):=by
    unfold E v tangentHalf tangentValue squareHalf;apply measurableSet_le <;> fun_prop
  have flip:((sample Q k).prod (sample Q m)).real (Prod.swap ⁻¹' (E (l:=k) w₂))=
      ((sample Q m).prod (sample Q k)).real (E (l:=k) w₂):=
    Measure.measurePreserving_swap.measureReal_preimage eM.nullMeasurableSet
  have sub:{z:Rows k p×Rows m p| Face (Fin.append z.1 z.2) j s (w₁ z.1+w₂ z.2) ∧ w₁ z.1+w₂ z.2≤d}
      ⊆E w₁∪Prod.swap ⁻¹' (E w₂):=by
    rintro ⟨x,y⟩ ⟨hc,cp⟩
    rcases split_face sizes x y j (add_nonneg (wn₁ x) (wn₂ y)) cp hc with ha|hb
    · exact Or.inl ha
    · apply Or.inr;change |tangentHalf n b j y+tangentHalf n b j x-s|≤_
      rwa [add_comm]
  apply (measureReal_mono sub).trans ((measureReal_union_le _ _).trans _)
  rw [flip]
  apply (add_le_add e₁ e₂).trans_eq;dsimp only [ε];ring

theorem observed_tilt {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n]
    (sizes:n=k+m) (bal₁:n≤3*k) (bal₂:n≤3*m)
    (P:ProbabilityMeasure (Vec p)) {M κ K L a hi:ℝ}
    (data:dataClass P M κ K) (ℓ j:Fin p) (hp:0≤hi) (acap:|a| *hi≤L)
    {s d u γ c:ℝ} (dn:0≤d) (cp:0<c) (ac:Intervals L u γ c) (gap:projectedGap P 1 u γ)
    (w₁:Rows k p→ℝ) (w₂:Rows m p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x):
    let τ:=(sample P (k+m)).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₂:=(sample P m).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let W:=fun x:Rows (k+m) p=>w₁ (halves k m x).1+w₂ (halves k m x).2
    let scatter:=6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a| *((M+2)/2))^2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    τ.real {x| Face x j s (W x) ∧ W x≤d}≤
      c*(3*((∫x,w₁ x ∂μ₁)+(∫y,w₂ y ∂μ₂))+4*(|s|+d)*scatter+6/n):=by
  intro τ μ₁ μ₂ W scatter wi₁ wi₂
  let g:=fun x:Vec p=>a*cut hi (x ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(x:Vec p):|g x|≤L:=by unfold g;rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap
  let Q:=rowTilt P g gm cap
  have law(i:ℕ):(sample P i).tilted (fun x=>∑l,a*cut hi (x l ℓ))=sample Q i:=sample_tilt_eq P g gm cap _
  let E:Set (Rows k p×Rows m p):={z| Face (Fin.append z.1 z.2) j s (w₁ z.1+w₂ z.2) ∧ w₁ z.1+w₂ z.2≤d}
  have app:Measurable (fun z:Rows k p×Rows m p=>Fin.append z.1 z.2):=by
    apply measurable_pi_lambda;intro i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.append_left] using (measurable_pi_apply j).comp (measurable_fst (β:=Rows m p))
    · simpa only [Fin.append_right] using (measurable_pi_apply j).comp (measurable_snd (α:=Rows k p))
  have ve:=((wm₁.comp measurable_fst).add (wm₂.comp measurable_snd))
  have cm:Measurable (fun x:Rows (k+m) p=>column x j):=by unfold column;fun_prop
  have em:MeasurableSet E:=(Face.meas j app ve).inter (measurableSet_le ve measurable_const)
  have eq:{x:Rows (k+m) p | Face x j s (W x) ∧ W x≤d}=(halves k m) ⁻¹' E:=by
    ext x;change _↔ Face (Fin.append (halves k m x).1 (halves k m x).2) j s _ ∧ _;rw [recover_halves];rfl
  have cut:MeasurePreserving (halves (α:=Vec p) k m) τ (μ₁.prod μ₂):=by
    dsimp only [τ,μ₁,μ₂];rw [law,law,law];exact iid_halves_preserving Q k m
  rw [eq,cut.measureReal_preimage em.nullMeasurableSet]
  exact joined_tilt sizes bal₁ bal₂ P data ℓ j hp acap dn cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 3. Tilted bounds for high thresholds -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


theorem clean_price {n p:ℕ} [NeZero n] (P:ProbabilityMeasure (Vec p)) {L H U:ℝ}
    (j:Fin p) {s:ℝ} (s2:2≤s) (hp:0<H) (ah:s/sqrt n*H≤L)
    (W:Rows n p→ℝ) (wm:Measurable W):
    let a:=s/sqrt n
    let τ:=(sample P n).tilted (fun x=>∑i,a*cut H (x i j))
    let B:Set (Rows n p):={x| Face x j s (W x) ∧ W x≤1/s}
    let E:Set (Rows n p):={x| x∈B ∧ (∀i,|x i j|≤H) ∧ 1-1/s^2≤coordinateEmpiricalSquare j x}
    (∫x:Rows n p,exp (∑i,a*cut H (x i j)) ∂sample P n)≤exp (s^2/2+U) →
    (sample P n).real E≤exp (2+U)*exp (-(s^2)/2)*τ.real B:=by
  intro a τ B E Z
  have sp:0<s:=by linarith
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let m:=sqrt (n:ℝ)
  have mp:0<m:=sqrt_pos.mpr np
  have ms:m^2=(n:ℝ):=sq_sqrt np.le
  have ap:0<a:=div_pos sp mp
  have s1:1≤s:=by linarith
  have s2one:1≤s^2:=(one_le_pow₀ s1)
  let g:=fun x:Rows n p=>∑i,a*cut H (x i j)
  have gm:Measurable g:=Finset.measurable_sum _ fun i _=>measurable_const.mul ((cut_measurable H).comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))
  have gi:Integrable (fun x=>exp (g x)) (sample P n):=int_bdd _ gm.exp (V:=exp (∑_:Fin n, L)) (fun x=>by
    rw [abs_of_pos (exp_pos _)];apply exp_le_exp.mpr;apply Finset.sum_le_sum;intro i _
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_cut_cap hp.le _)) ap.le).trans ah)
  have cm:Measurable (fun x:Rows n p=>column x j):=by unfold column;fun_prop
  have qm:Measurable (coordinateEmpiricalSquare (n:=n) j):=by unfold coordinateEmpiricalSquare;fun_prop
  have bm:MeasurableSet B:=(Face.meas j measurable_id wm).inter (measurableSet_le wm measurable_const)
  have caps(i:Fin n):MeasurableSet {x:Rows n p| |x i j|≤H}:=measurableSet_le (((measurable_pi_apply j).comp (measurable_pi_apply i)).abs) measurable_const
  have cape:MeasurableSet {x:Rows n p|∀i,|x i j|≤H}:=by
    rw [show {x:Rows n p|∀i,|x i j|≤H}=⋂i:Fin n,{x:Rows n p| |x i j|≤H} by ext x;simp]
    exact MeasurableSet.iInter caps
  have em:MeasurableSet E:=bm.inter (cape.inter (measurableSet_le measurable_const qm))
  have lower(x)(hx:x∈E):s^2-2≤g x:=by
    obtain ⟨⟨close,wc⟩,good,scatter⟩:=hx
    let q:=coordinateEmpiricalSquare j x
    let Y:=∑i,x i j
    let V:=∑i,(x i j)^2
    let r:=sqrt q
    have vn:0≤V:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have qn:0≤q:=div_nonneg vn np.le
    have rn:0≤r:=sqrt_nonneg _
    have r2:r^2=q:=sq_sqrt qn
    have eps:1/s^2≤1:=(div_le_one (sq_pos_of_pos sp)).mpr s2one
    have rlo:1-1/s^2≤r:=by
      by_cases u:1≤r
      · linarith only [u,show 0≤1/s^2 by positivity]
      · have k:=mul_nonneg rn (sub_nonneg.mpr (le_of_not_ge u));change 1-1/s^2≤q at scatter;nlinarith only [k,r2,scatter]
    have qpos:0<q:=by
      have s4:(2:ℝ)^2≤s^2:=pow_le_pow_left₀ (by norm_num) s2 2
      have frac:1/s^2<1:=(div_lt_one (sq_pos_of_pos sp)).mpr (by nlinarith only [s4])
      exact (sub_pos.mpr frac).trans_le scatter
    have vp:0<V:=by by_contra! b;exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg b np.le)) qpos
    have id:g x=s*(column x j*r):=by
      have e(i):cut H (x i j)=x i j:=if_pos (good i)
      dsimp only [g];simp_rw [e];rw [←Finset.mul_sum]
      change (s/m)*Y=s*((Y/sqrt V)*sqrt (V/n));rw [Real.sqrt_div vn];change (s/m)*Y=s*((Y/sqrt V)*(sqrt V/m))
      field_simp [(sqrt_pos.mpr vp).ne',mp.ne']
    have ss:s*(column x j)≥s^2-1:=by
      have low:s-1/s≤column x j:=by linarith only [close.1,wc]
      have z:=mul_le_mul_of_nonneg_left low sp.le
      have eq:s*(s-1/s)=s^2-1:=by field_simp;ring
      rwa [eq] at z
    have prod:=mul_le_mul ss rlo (sub_nonneg.mpr eps) (show 0≤s*column x j from le_trans (sub_nonneg.mpr s2one) ss)
    have eq:(s^2-1)*(1-1/s^2)=s^2-2+1/s^2:=by field_simp;ring
    rw [id,←mul_assoc];exact (show s^2-2≤(s^2-1)*(1-1/s^2) by rw [eq];linarith only [show 0≤1/s^2 by positivity]).trans prod
  have sub:E⊆B:=fun _ h=>h.1
  have price:=tilted_event_pricing (sample P n) g (s^2-2) E em gi lower
  have h:=mul_le_mul (mul_le_mul_of_nonneg_right Z (exp_nonneg (-(s^2-2))))
    (measureReal_mono (μ:=τ) sub) (measureReal_nonneg) (mul_nonneg (exp_nonneg _) (exp_nonneg _))
  apply price.trans (h.trans_eq _)
  congr 1
  rw [←exp_add,←exp_add];congr 1;ring
theorem relative_price {M L Z0:ℝ} (Mn:0≤M) (_Zn:0≤Z0):∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → ∀(j:Fin p) {s h:ℝ},3≤s → s^3/sqrt n≤ρ → 0<h → (s/sqrt n)*h≤L → s*sqrt n/h^3≤Z0 →
    ∀(W:Rows n p→ℝ),Measurable W →
    let B:Set (Rows n p):={x| Face x j s (W x) ∧ W x≤1/s}
    let μ:=(sample P n).tilted (fun x=>∑i,(s/sqrt n)*cut h (x i j))
    (sample P n).real B≤C*exp (-(s^2)/2)*(μ.real B+1/n+n/(s*h^4)):=by
  obtain ⟨τ,V,τp,Vn,mills⟩:=observed_iid_coordinate_mills Mn
  let A:=4*(1+M)
  let ρ:=min (1/A) (min 1 (τ/16))
  let U:=exp (2+(M*Z0+(4+exp 1)*exp L*(1+M)))
  let LC:=864*(1+M)
  let H:=2*M*V*exp 3
  have Ap:0<A:=by dsimp only [A];positivity
  have A1:1≤A:=by dsimp only [A];linarith
  have Up:0<U:=exp_pos _
  have Ln:0≤LC:=by dsimp only [LC];positivity
  have Hn:0≤H:=by dsimp only [H];positivity
  have ρp:0<ρ:=by dsimp only [ρ];positivity
  refine ⟨ρ,U+LC+H,ρp,by positivity,?_⟩
  intro n p _ _ P κ K data j s h hs range hp lever bias W wm B μ
  let m:=sqrt (n:ℝ)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have mp:0<m:=sqrt_pos.mpr np
  have ms:m^2=(n:ℝ):=sq_sqrt np.le
  let t:=s-3/s
  have sp:0<s:=by linarith
  have s3:s^3≤m:=by apply (div_le_one mp).mp;exact range.trans ((min_le_right ..).trans (min_le_left ..))
  have sc:s^3/m≤1:=(div_le_one mp).mpr s3
  have s2nine:(3:ℝ)^2≤s^2:=pow_le_pow_left₀ (by norm_num) hs 2
  have st:t≤s:=by dsimp [t];linarith only [show 0≤3/s by positivity]
  have tlo:s/2≤t:=by dsimp only [t];rw [le_sub_iff_add_le,←le_sub_iff_add_le'];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
  have t1:1≤t:=(show 1≤s/2 by linarith only [hs]).trans tlo
  have tp:0<t:=zero_lt_one.trans_le t1
  have small:2*((1+t)^3/m)≤τ:=by
    have u:=pow_le_pow_left₀ (show 0≤1+t by positivity) (by linarith only [st,hs]:1+t≤2*s) 3
    have v:=div_le_div_of_nonneg_right u mp.le
    have eq:(2*s)^3/m=8*(s^3/m):=by ring
    have rc:s^3/m≤τ/16:=range.trans ((min_le_right ..).trans (min_le_right ..))
    rw [eq] at v;linarith only [v,rc]
  have n4:4≤n:=by
    have low:(3:ℝ)^3≤s^3:=pow_le_pow_left₀ (by norm_num) hs 3
    have m2:2≤m:=by linarith
    have z:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) m2 2
    rw [ms] at z;exact_mod_cast (show (4:ℝ)≤n by linarith)
  have scal:4*(1+M)*s^6≤n:=by
    have z:s^3/m≤1/A:=range.trans (min_le_left ..)
    have z':s^3≤m/A:=((div_le_iff₀ mp).mp z).trans_eq (by ring)
    have za:A*s^3≤m:=by rw [mul_comm];exact (le_div_iff₀ Ap).mp z'
    have y:=mul_le_mul za s3 (show 0≤s^3 by positivity) mp.le
    rw [←sq,ms] at y
    exact (by dsimp only [A];ring :4*(1+M)*s^6=A*s^3*s^3).le.trans y
  let E:Set (Rows n p):={x| x∈B ∧ (∀i,|x i j|≤h) ∧ 1-1/s^2≤coordinateEmpiricalSquare j x}
  let Small:Set (Rows n p):={x|coordinateEmpiricalSquare j x≤1-1/s^2}
  let Large:Set (Rows n p):={x| (∃i,h < |x i j|) ∧ t^2+2≤(column x j)^2}
  have meet:B⊆E∪Small∪Large:=by
    intro x hx;by_cases us:1-1/s^2≤coordinateEmpiricalSquare j x
    · by_cases good:∀i,|x i j|≤h
      · exact Or.inl (Or.inl ⟨hx,good,us⟩)
      · apply Or.inr;push_neg at good;refine ⟨good,?_⟩
        obtain ⟨cl,cap⟩:=hx
        have lo:s-1/s≤column x j:=by linarith only [cl.1,cap]
        have diff:0≤s-1/s:=by rw [sub_nonneg];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
        have a:=pow_le_pow_left₀ diff lo 2
        have id:(s-1/s)^2-(t^2+2)=(2*s^2-8)/s^2:=by dsimp only [t];field_simp;ring
        have goodd:0≤(2*s^2-8)/s^2:=div_nonneg (by nlinarith only [s2nine]) (sq_nonneg _)
        exact (by linarith only [id,goodd]:t^2+2≤(s-1/s)^2).trans a
    · exact Or.inl (Or.inr (le_of_not_ge us))
  let a:=s/m
  let c:=(4+exp 1)*exp L
  have g:(∫x:Rows n p,exp (∑i,(s/sqrt n)*cut h (x i j)) ∂sample P n)≤exp (s^2/2+(M*Z0+c*(1+M))):=by
    apply (cut_linear_mgf_general P data j hp (div_nonneg sp.le mp.le) lever).trans
    apply exp_le_exp.mpr
    have eq:(n:ℝ)*(a*(M/h^3)+a^2/2+c*a^3*(1+M))=M*(s*m/h^3)+s^2/2+c*(1+M)*(s^3/m):=by dsimp only [a];rw [←ms];field_simp;ring
    change _≤s^2/2+(M*Z0+c*(1+M));change (n:ℝ)*(a*(M/h^3)+a^2/2+c*a^3*(1+M))≤_
    rw [eq]
    have cpos:0≤c*(1+M):=by dsimp [c];positivity
    linarith only [mul_le_mul_of_nonneg_left bias Mn,mul_le_mul_of_nonneg_left sc cpos]
  have clean:(sample P n).real E≤U*exp (-(s^2)/2)*μ.real B:=clean_price P j (by linarith) hp lever W wm g
  have floor:(sample P n).real Small≤LC*exp (-(s^2)/2)/n:=lower_square P data j (by linarith) scal
  have big:(sample P n).real Large≤H*exp (-(s^2)/2)*(n/(s*h^4)):=by
    have z:=high_observation_debit P data mills Vn j hp n4 t1 small
    have tail: exp (-(t^2)/2)≤exp 3*exp (-(s^2)/2):=by
      rw [←exp_add];apply exp_le_exp.mpr
      have eq:t^2=s^2-6+(3/s)^2:=by dsimp only [t];field_simp;ring
      linarith only [eq,sq_nonneg (3/s)]
    have inv:1/t≤2/s:=(div_le_div_iff₀ tp sp).mpr (by simpa only [one_mul,mul_comm (2:ℝ) t] using (div_le_iff₀ (by norm_num:0<(2:ℝ))).mp tlo)
    have wt:V*exp (-(t^2)/2)/t≤V*(exp 3*exp (-(s^2)/2))*(2/s):=by
      rw [div_eq_mul_one_div];exact mul_le_mul (mul_le_mul_of_nonneg_left tail Vn) inv (by positivity) (by positivity)
    have hc:0≤(n:ℝ)*(M/h^4):=by positivity
    apply z.trans ((mul_le_mul_of_nonneg_left wt hc).trans_eq _)
    dsimp only [H];field_simp;ring
  have sum:=((measureReal_mono (μ:=sample P n) meet).trans (measureReal_union_le ..)).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add clean floor)) big)
  apply sum.trans
  let f:=exp (-(s^2)/2)
  have c₁:U≤U+LC+H:=by linarith
  have c₂:LC≤U+LC+H:=by linarith
  have c₃:H≤U+LC+H:=by linarith
  have h₁:=mul_le_mul_of_nonneg_right c₁ (mul_nonneg (exp_nonneg (-(s^2)/2)) (show 0≤μ.real B from measureReal_nonneg))
  have h₂:=mul_le_mul_of_nonneg_right c₂ (show 0≤f/n by dsimp only [f];positivity)
  have h₃:=mul_le_mul_of_nonneg_right c₃ (show 0≤f*(n/(s*h^4)) by dsimp only [f];positivity)
  change U*f*μ.real B+LC*f/n+H*f*(n/(s*h^4))≤(U+LC+H)*f*(μ.real B+1/n+n/(s*h^4))
  change U*(f*μ.real B)≤(U+LC+H)*(f*μ.real B) at h₁
  convert add_le_add (add_le_add h₁ h₂) h₃ using 1 <;> ring

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 4. A high threshold in one coordinate -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


theorem high_face {M L Z0 u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (ln:0≤L) (Mn:0≤M) (Zn:0≤Z0):∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → projectedGap P 1 u γ → ∀(j:Fin p) {s H:ℝ},3≤s → s^3/sqrt (k+l:ℕ)≤ρ → 0<H → (s/sqrt (k+l:ℕ))*H≤L → s*sqrt (k+l:ℕ)/H^3≤Z0 →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) →
    let N:=k+l
    let a:=s/sqrt N
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut H (x i j))
    let μ₂:=(sample P l).tilted (fun x=>∑i,a*cut H (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    (sample P N).real {x| Face x j s (W x) ∧ W x≤1/s} ≤
      C*exp (-(s^2)/2)*((∫x,w₁ x ∂μ₁)+(∫x,w₂ x ∂μ₂)+s^3/N+N/(s*H^4)):=by
  obtain ⟨r,C,rp,Cp,rel⟩:=relative_price (L:=L) Mn Zn
  obtain ⟨c,cp,ac⟩:=intervals ln up r0 r1
  let U:=6*exp (2*L)*(M+1)
  let V:=2*(exp (2*L)*((M+2)/2))^2
  let S:=U+V
  let F:=c*(3+8*S+6)+1
  have un:0≤U:=by dsimp only [U];positivity
  have vn:0≤V:=by dsimp only [V];positivity
  have sn:0≤S:=by dsimp only [S];positivity
  have Fp:0<F:=by dsimp only [F];positivity
  refine ⟨r,C*F,rp,mul_pos Cp Fp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ K data gap j s H hs range hpos lever bias w₁ w₂ wm₁ wm₂ wn₁ wn₂ N a μ₁ μ₂ W wi₁ wi₂
  let m:=sqrt (N:ℝ)
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have mp:0<m:=sqrt_pos.mpr np
  have ms:m^2=(N:ℝ):=sq_sqrt np.le
  have sp:0<s:=by linarith
  have s1:1≤s:=by linarith
  have s2:1≤s^2:=one_le_pow₀ s1
  have s3:1≤s^3:=one_le_pow₀ s1
  have lev:|a| * H≤L:=by rw [abs_of_nonneg (show 0≤a from (div_pos sp mp).le)];exact lever
  have den:0≤1/s:=by positivity
  have hp:0<H:=hpos
  have hm₁:Measurable (fun x:Rows N p=>(halves k l x).1):=measurable_pi_lambda _ (fun i=>measurable_pi_apply _)
  have hm₂:Measurable (fun x:Rows N p=>(halves k l x).2):=measurable_pi_lambda _ (fun i=>measurable_pi_apply _)
  have wm:Measurable W:=(wm₁.comp hm₁).add (wm₂.comp hm₂)
  let Q:=(sample P N).tilted (fun x=>∑i,a*cut H (x i j))
  let E:Set (Rows N p):={x| Face x j s (W x) ∧ W x≤1/s}
  have z:(sample P N).real E≤C*exp (-(s^2)/2)*(Q.real E+1/N+N/(s*H^4)):=
    rel P data j hs range hp lever bias W wm
  let ev:=(∫x,w₁ x ∂μ₁)+(∫x,w₂ x ∂μ₂)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  let scatter:=6*exp (2*L)*(M+1)/N+2*(exp (2*L)*|a| *((M+2)/2))^2
  have cost:Q.real E≤c*(3*ev+4*(|s|+1/s)*scatter+6/N):=
    observed_tilt (n:=N) rfl bal₁ bal₂ P data j j hp.le lev den cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂
  have e1:1/s≤s:=(div_le_iff₀ sp).mpr (by nlinarith only [s2])
  have scat:scatter=(U+V*s^2)/N:=by
    dsimp only [scatter];rw [abs_of_nonneg (show 0≤a from (div_pos sp mp).le)]
    change U/(N:ℝ)+2*(exp (2*L)*(s/m)*((M+2)/2))^2=(U+V*s^2)/N
    rw [←ms];dsimp only [V];ring
  let d:=s^3/(N:ℝ)
  have dn:0≤d:=by dsimp only [d];positivity
  have dd:1/(N:ℝ)≤d:=div_le_div_of_nonneg_right s3 np.le
  have delta:4*(|s|+1/s)*scatter ≤8*S*d:=by
    rw [scat,abs_of_pos sp]
    have hi:U+V*s^2≤S*s^2:=by dsimp only [S];nlinarith only [mul_le_mul_of_nonneg_left s2 un]
    have z:=mul_le_mul (show 4*(s+1/s)≤4*(2*s) by linarith only [e1])
      (div_le_div_of_nonneg_right hi np.le) (by positivity) (by positivity)
    exact z.trans_eq (by dsimp only [d];ring)
  have total:Q.real E+1/N≤F*(ev+d):=by
    apply (add_le_add cost dd).trans
    have d6:6/(N:ℝ)≤6*d:=by rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left dd (by norm_num)
    apply (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (le_refl (3*ev+4*(|s|+1/s)*scatter)) d6) cp.le) d).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left delta (3*ev)) (6*d)) cp.le) (le_refl d)).trans
    dsimp only [F]
    nlinarith only [mul_nonneg cp.le dn,mul_nonneg cp.le en,mul_nonneg (mul_nonneg cp.le sn) en,en]
  have F1:1≤F:=by dsimp only [F];linarith only [mul_nonneg cp.le (show 0≤3+8*S+6 by positivity)]
  have large:(N:ℝ)/(s*H^4)≤F*(N/(s*H^4)):=le_mul_of_one_le_left (by positivity) F1
  have fin:Q.real E+1/N+N/(s*H^4)≤F*(ev+d+N/(s*H^4)):=(add_le_add total large).trans_eq (by ring)
  apply z.trans ((mul_le_mul_of_nonneg_left fin (mul_nonneg Cp.le (exp_nonneg _))).trans_eq _)
  dsimp only [d,ev];ring

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 5. Bounded and negative thresholds -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


theorem low_face {M B u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Bn:0≤B):∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → projectedGap P 1 u γ → ∀(j:Fin p) {s:ℝ},|s|≤B →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    let N:=k+l
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (sample P N).real {x| Face x j s (W x) ∧ W x≤1} ≤
      C*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)+1/N):=by
  obtain ⟨c,cp,ac⟩:=intervals (L:=0) (by norm_num) up r0 r1
  let V:=24*(B+1)*(M+1)+6
  let C:=c*(3+V)
  have Vn:0≤V:=by dsimp only [V];positivity
  have Cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,Cp,?_⟩
  intro k l p _ _ _ bg₁ bg₂ P κ K data gap j s cap w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂ N W
  let E:Set (Rows N p):={x| Face x j s (W x)∧W x≤1}
  let ev:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have law(i:ℕ):(sample P i).tilted (fun x=>∑j':Fin i,(0:ℝ)*cut 0 (x j' j))=sample P i:=by simp
  have q:=observed_tilt (n:=N) rfl bg₁ bg₂ P data j j (le_refl (0:ℝ)) (a:=0) (s:=s) (L:=0)
    (by norm_num) (d:=1) zero_le_one cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂
  simp only [law,mul_zero,Finset.sum_const_zero,tilted_const,Real.exp_zero,one_mul,mul_one,abs_zero,zero_mul,zero_pow (by decide:2≠0),add_zero] at q
  have cost:(sample P N).real E≤c*(3*ev+4*(|s|+1)*(6*(M+1)/N)+6/N):=q wi₁ wi₂
  have sc:4*(|s|+1)*(6*(M+1)/(N:ℝ))+6/N≤V/N:=by
    apply (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right cap 1) (by norm_num: (0:ℝ)≤4)) (by positivity:0≤6*(M+1)/(N:ℝ))) _).trans_eq
    dsimp only [V];ring
  apply cost.trans
  change _≤c*(3+V)*(ev+1/N)
  rw [mul_assoc c,add_assoc (3*ev)]
  apply mul_le_mul_of_nonneg_left _ cp.le
  apply (add_le_add_left sc (3*ev)).trans
  rw [div_eq_mul_one_div V]
  have extra:0≤V*ev+3*(1/(N:ℝ)):=by positivity
  exact (le_add_of_nonneg_right extra).trans_eq (by ring)

theorem low_union {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K) (ep:0<η):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s:ℝ},s≤3 → η≤gaussianMaxCDF A s →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    let N:=k+l
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (sample P N).real {x| Hit x s (W x)} ≤
      C*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)+1/N):=by
  have te:=tendsto_cdf_atBot (gaussianReal 0 1)
  obtain ⟨b,hb⟩:=(te.eventually (eventually_lt_nhds ep)).exists
  let B:=3+|b|
  have Bn:0≤B:=by dsimp only [B];positivity
  obtain ⟨C,cp,scalar⟩:=low_face up r0 r1 Mn Bn
  let G:=exp (((2:ℝ)^K-1)*(-log η))
  have gp:0<G:=exp_pos _
  have tp:0<normalTail 3:=by
    have cp:=normalTailConstant_pos
    exact (show 0<normalTailConstant*exp (-(3:ℝ)^2/2)/(1+3) by positivity).trans_le (normal_tail_lower (by norm_num))
  let P0:=G/normalTail 3
  have ppos:0<P0:=div_pos gp tp
  refine ⟨P0*C+1,by positivity,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data gap fac s su central w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂ N W
  have diag(j):(∑i,A j i*A j i)=1:=(fac j j).trans ((gaussian_class_from_data P data).1 j).2
  have lb:b≤s:=by
    have one:=central.trans (WildWinnerShift.gaussian_max_marginal_tail A diag s).1
    have c:(gaussianReal 0 1).real (Iic b)<η:=by simpa only [cdf_eq_real] using hb
    exact le_of_not_ge (fun h=>not_le_of_gt c (one.trans (measureReal_mono (Iic_subset_Iic.mpr h))))
  have cap:|s|≤B:=by
    dsimp only [B];exact abs_le.mpr ⟨by linarith only [neg_abs_le b,lb],by linarith only [su,abs_nonneg b]⟩
  have size:(p:ℝ)≤P0:=by
    have den:=central_gaussian_tail_budget P A data fac Kp ep central
    have tail:normalTail 3≤normalTail s:=measureReal_mono (Ioi_subset_Ioi su)
    exact (le_div_iff₀ tp).mpr ((mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg p)).trans den)
  let m:ℝ:=N
  let ev:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  let E:=fun j:Fin p=>{x:Rows N p| Face x j s (W x) ∧ W x≤1}
  let Bad:Set (Rows N p):={x|1<W x}
  have sub:{x:Rows N p| Hit x s (W x)}⊆(⋃j,E j)∪Bad:=by
    intro x close
    by_cases w:W x≤1
    · obtain ⟨j,hj⟩:=close
      apply Or.inl; exact Set.mem_iUnion.mpr ⟨j,hj,w⟩
    · exact Or.inr (lt_of_not_ge w)
  have each(j):(sample P N).real (E j)≤C*(ev+1/m):=
    scalar bal₁ bal₂ P data gap j cap w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂
  have priced:=(measureReal_iUnion_fintype_le (μ:=sample P N) E).trans (sum_le_sum (s:=Finset.univ) fun j _=>each j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at priced
  have risk:(sample P N).real Bad≤ev:=by
    have z:=plain_width_risk P w₁ w₂ wi₁ wi₂ wn₁ wn₂ (show (0:ℝ)<1 by norm_num)
    simpa only [div_one] using z
  have nn:0≤1/m:=by dsimp only [m];positivity
  apply ((measureReal_mono sub).trans (measureReal_union_le ..)).trans ((add_le_add priced risk).trans _)
  change (p:ℝ)*(C*(ev+1/m))+ev≤(P0*C+1)*(ev+1/m)
  convert add_le_add (mul_le_mul_of_nonneg_right size (mul_nonneg cp.le (add_nonneg en nn))) (le_add_of_nonneg_right (a:=ev) nn) using 1;ring

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 6. Summing over all large faces -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


theorem high_union {M K η L Z0 u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (ln:0≤L) (Mn:0≤M) (Zn:0≤Z0) (Kp:0<K) (ep:0<η):
    ∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d h:ℝ},3≤s → η≤gaussianMaxCDF A s → s^3/sqrt (k+l:ℕ)≤ρ →
    0<h → (s/sqrt (k+l:ℕ))*h≤L → s*sqrt (k+l:ℕ)/h^3≤Z0 → 0≤d →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) →
    let N:=k+l
    let τ:=fun m (j:Fin p)=>(sample P m).tilted (fun x=>∑i,(s/sqrt N)*cut h (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (∀j, Integrable w₁ (τ k j) ∧ Integrable w₂ (τ l j) ∧
      (∫x,w₁ x ∂τ k j)+(∫x,w₂ x ∂τ l j)≤d) →
    Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    (sample P N).real {x| Hit x s (W x)}
      ≤C*((1+sqrt (2*log p))*(d+s^3/N)+N/h^4) + s*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)):=by
  obtain ⟨ρ,C,rp,cp,scalar⟩:=high_face up r0 r1 ln Mn Zn
  let V:=centralSlabConstant K η
  let C':=sqrt (2*π)*V
  have Vp:0<V:=by
    dsimp only [V,centralSlabConstant]
    have h:=normalTailConstant_pos
    positivity
  have C'p:0<C':=by dsimp only [C'];positivity
  let G:=exp (((2:ℝ)^K-1)*(-log η))
  let H:=2*G/normalTailConstant
  have gp:0<G:=exp_pos _
  have hp:0<H:=div_pos (mul_pos (by norm_num) gp) normalTailConstant_pos
  refine ⟨ρ,C*(C'+H),rp,by positivity,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data gap fac s d h hs central range hpos lever bias dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ N τ W widths i₁ i₂
  let E:=fun j:Fin p=>{x:Rows N p| Face x j s (W x) ∧ W x≤1/s}
  have sub:{x:Rows N p| Hit x s (W x) ∧ W x≤1/s}⊆⋃j,E j:=by
    rintro x ⟨close,cap⟩
    obtain ⟨j,hj⟩:=close
    exact Set.mem_iUnion.mpr ⟨j,hj,cap⟩
  let z:=exp (-(s^2)/2)
  have zp:0<z:=exp_pos _
  have each(j): (sample P N).real (E j)≤C*z*(d+s^3/N+N/(s*h^4)):=by
    have h:=scalar bal₁ bal₂ P data gap j hs range hpos lever bias w₁ w₂ wm₁ wm₂ wn₁ wn₂ (widths j).1 (widths j).2.1
    apply h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right (widths j).2.2 _) _) (mul_nonneg cp.le zp.le))
  have zsum:=((measureReal_mono (μ:=sample P N) sub).trans (measureReal_iUnion_fintype_le E)).trans (sum_le_sum (s:=Finset.univ) fun j _=>each j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at zsum
  let D:=1+sqrt (2*log (p:ℝ))
  have dens:=central_gaussian_marginal_density P A data fac Kp ep central (le_refl s)
  rw [WildCountSupport.ScalarEdgeworth.density_closed] at dens
  have sqp:0<sqrt (2*π):=by positivity
  have g:(p:ℝ)*z≤C'*D:=by
    change (p:ℝ)*((sqrt (2*π))⁻¹*z)≤V*D at dens
    calc (p:ℝ)*z =sqrt (2*π)*((p:ℝ)*((sqrt (2*π))⁻¹*z)):=by field_simp
         _ ≤sqrt (2*π)*(V*D):=mul_le_mul_of_nonneg_left dens sqp.le
         _ =_:=by dsimp only [C'];ring
  have one:1≤s:=by linarith
  have sp:0<s:=by linarith
  let c:=normalTailConstant
  have cp0:0<c:=normalTailConstant_pos
  have mills:=normal_tail_lower sp.le
  have den:=central_gaussian_tail_budget P A data fac Kp ep central
  have price:(p:ℝ)*z/s≤H:=by
    have j: (p:ℝ)*(c*z/(1+s))≤G:=(mul_le_mul_of_nonneg_left mills (Nat.cast_nonneg _)).trans den
    have f:(p:ℝ)*(c*z)≤G*(1+s):=(div_le_iff₀ (by positivity)).mp (by rwa [mul_div_assoc])
    have e:((p:ℝ)*z/s)*c≤2*G:=by
      apply (le_of_mul_le_mul_right (a:=s) _ sp)
      calc (p*z/s)*c*s=(p:ℝ)*(c*z):=by field_simp;ring
           _ ≤G*(1+s):=f
           _ ≤_:=by nlinarith only [mul_le_mul_of_nonneg_left one gp.le]
    exact (le_div_iff₀ cp0).mpr e
  have pos:0≤C*(d+s^3/N):=by positivity
  have pos2:0≤C*(N/h^4):=by positivity
  have left:=mul_le_mul_of_nonneg_right g pos
  have right:=mul_le_mul_of_nonneg_right price pos2
  have high:(sample P N).real {x| Hit x s (W x) ∧ W x≤1/s}≤
      C*(C'+H)*(D*(d+s^3/N)+N/h^4):=by
    apply zsum.trans
    have eq:(p:ℝ)*(C*z*(d+s^3/N+N/(s*h^4)))=(p*z)*(C*(d+s^3/N))+(p*z/s)*(C*(N/h^4)):=by field_simp;ring
    rw [eq];apply (add_le_add left right).trans
    have a:C'≤C'+H:=le_add_of_nonneg_right hp.le
    have b:H≤C'+H:=le_add_of_nonneg_left C'p.le
    have dpos:0≤D:=by dsimp only [D];positivity
    calc (C'*D)*(C*(d+s^3/N))+H*(C*(N/h^4))≤((C'+H)*D)*(C*(d+s^3/N))+(C'+H)*(C*(N/h^4)):=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a dpos) pos) (mul_le_mul_of_nonneg_right b pos2)
         _ =_:=by ring
  have sub':{x:Rows N p| Hit x s (W x)}⊆{x| Hit x s (W x) ∧ W x≤1/s}∪{x|1/s<W x}:=by
    intro x hx;rcases le_or_gt (W x) (1/s) with good|bad;exact Or.inl ⟨hx,good⟩;exact Or.inr bad
  have risk:=plain_width_risk P w₁ w₂ i₁ i₂ wn₁ wn₂ (one_div_pos.mpr sp)
  apply ((measureReal_mono (μ:=sample P N) sub').trans (measureReal_union_le ..)).trans
  exact add_le_add high (risk.trans_eq (by rw [div_div_eq_mul_div,div_one,mul_comm]))

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 7. Central Gaussian thresholds -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


theorem central_faces {M K η c u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K) (ep:0<η) (eu:η<1) (cp:0<c):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d:ℝ},η≤gaussianMaxCDF A s → gaussianMaxCDF A s≤1-η → 0≤d →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) →
    let N:=k+l
    let H:=c*sqrt N/sqrt (logSize N p)
    let τ:=fun m (j:Fin p)=>(sample P m).tilted (fun x=>∑i,(s/sqrt N)*cut H (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    (∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)≤d →
    (3≤s → ∀j, Integrable w₁ (τ k j) ∧ Integrable w₂ (τ l j) ∧
      (∫x,w₁ x ∂τ k j)+(∫x,w₂ x ∂τ l j)≤d) →
    (sample P N).real {x| Hit x s (W x)} ≤
      C*((1+sqrt (2*log p))*d+(rate N p)^2):=by
  let S:=gaussianSaddleCap η
  have Sn:0≤S:=sqrt_nonneg _
  have c4:0≤1/c^4:=by positivity
  obtain ⟨r,U,rp,Up,high⟩:=high_union up r0 r1 (show 0≤S*c by positivity) Mn (show 0≤S/c^3 by positivity) Kp ep
  obtain ⟨F,Fp,low⟩:=low_union up r0 r1 Mn Kp ep
  let ε:=min 1 (r/(1+S^3))
  have εp:0<ε:=by dsimp only [ε];positivity
  have eps:0≤1/ε^2:=by positivity
  let C:=1/ε^2+F+U*(1+3*S^3+1/c^4)+S+1
  have Cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,Cp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data gap fac s d central upper dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ N H τ W i₁ i₂ mean tilt
  let q:=1+sqrt (2*log (p:ℝ))
  let m:=sqrt (N:ℝ)
  let t:=rate N p
  let D:=logSize N p
  have d1:1≤D:=logSize_ge_one N p
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have mp:0<m:=sqrt_pos.mpr np
  have te:t=D*sqrt D/m:=rate_sqrt_form
  have tn:0≤t:=(positive_rate N p).le
  have dp:0<D:=by linarith only [d1]
  have ms:m^2=(N:ℝ):=sq_sqrt np.le
  have ts:t^2=D^3/N:=by rw [te,div_pow,mul_pow,sq_sqrt dp.le,ms];ring
  have lo:1/(N:ℝ)≤t^2:=by rw [ts];exact div_le_div_of_nonneg_right (one_le_pow₀ d1) np.le
  have q1:1≤q:=by dsimp only [q];linarith only [sqrt_nonneg (2*log (p:ℝ))]
  have qd:0≤q*d:=mul_nonneg (zero_le_one.trans q1) dn
  have sum:0≤q*d+t^2:=add_nonneg qd (sq_nonneg _)
  by_cases small:t≤ε
  · have ru:t≤1:=small.trans (min_le_left ..)
    by_cases hs:3≤s
    · have sn:0≤s:=by linarith
      have h:=compatibility_at_hi (n:=N) P A data fac ep eu cp sn upper ru
      change 0<H ∧ s^3/m≤S^3*t ∧ (s/m)*H≤S*c ∧ s*m/H^3≤S/c^3 ∧ (N:ℝ)/H^4≤(1/c^4)*t ∧ s≤S*q ∧ q/m≤3*t at h
      obtain ⟨hp,cu,lev,bias,four,scale,risk⟩:=h
      have re:t≤r/(1+S^3):=small.trans (min_le_right ..)
      have tri:s^3/m≤r:=cu.trans (by
        have f:=(le_div_iff₀ (show 0<1+S^3 by positivity)).mp re
        nlinarith only [f,tn])
      let w:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
      have w0:0≤w:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
      have z: (sample P N).real {x| Hit x s (W x)}≤U*(q*(d+s^3/N)+(N:ℝ)/H^4)+s*w:=
        high bal₁ bal₂ P A data gap fac hs central tri hp lev bias dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ (tilt hs) i₁ i₂
      have h₁:q*(s^3/(N:ℝ))≤3*S^3*t^2:=by
        apply le_trans _ (show (3*t)*(S^3*t)=3*S^3*t^2 by ring).le
        have e:=mul_le_mul risk cu (show 0≤s^3/m by positivity) (by positivity)
        exact le_trans (by rw [←ms];exact (by ring : q*(s^3/m^2)=q/m*(s^3/m)).le) e
      have h₂:(N:ℝ)/H^4≤(1/c^4)*t^2:=by
        have id:(N:ℝ)/H^4=(1/c^4)*(D^2/N):=by
          change (N:ℝ)/(c*m/sqrt D)^4=_
          rw [div_pow,mul_pow,show (sqrt D)^4=D^2 by rw [show 4=2*2 from rfl,pow_mul,sq_sqrt dp.le],
            show m^4=(N:ℝ)^2 by rw [show 4=2*2 from rfl,pow_mul,ms]]
          field_simp;ring
        rw [id,ts]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_right₀ d1 (by decide:2≤3)) np.le) c4
      have cap:q*(d+s^3/N)+(N:ℝ)/H^4≤q*d+(3*S^3+1/c^4)*t^2:=by
        rw [mul_add,add_assoc,add_mul (3*S^3)];exact add_le_add_left (add_le_add h₁ h₂) _
      have cap':s*w≤S*(q*d):=(mul_le_mul scale mean w0 (mul_nonneg Sn (zero_le_one.trans q1))).trans_eq (by ring)
      apply z.trans ((add_le_add (mul_le_mul_of_nonneg_left cap Up.le) cap').trans _)
      have a₀:0≤1/ε^2:=by positivity
      have bsc:U+S≤C:=by dsimp only [C];nlinarith only [a₀,Fp.le,mul_nonneg Up.le c4,mul_nonneg Up.le (pow_nonneg Sn 3)]
      have btr:U*(3*S^3+1/c^4)≤C:=by dsimp only [C];nlinarith only [a₀,Fp.le,Sn,Up.le]
      change _≤C*(q*d+t^2)
      convert add_le_add (mul_le_mul_of_nonneg_right bsc qd) (mul_le_mul_of_nonneg_right btr (sq_nonneg t)) using 1 <;> ring
    · have z:=low bal₁ bal₂ P A data gap fac (le_of_not_ge hs) central w₁ w₂ wm₁ wm₂ wn₁ wn₂ i₁ i₂
      have a:=add_le_add (mean.trans (le_mul_of_one_le_left dn q1)) lo
      have cmajor:F≤C:=by dsimp only [C];linarith only [eps,mul_nonneg Up.le (show 0≤1+3*S^3+1/c^4 by positivity),Sn]
      exact z.trans ((mul_le_mul_of_nonneg_left a Fp.le).trans (mul_le_mul_of_nonneg_right cmajor sum))
  · have unit:(sample P N).real {x| Hit x s (W x)}≤1:=measureReal_le_one
    have one:1≤(1/ε^2)*t^2:=by rw [one_div,mul_comm,←div_eq_mul_inv];exact (one_le_div (sq_pos_of_pos εp)).mpr (pow_le_pow_left₀ εp.le (le_of_not_ge small) 2)
    have cmajor:1/ε^2≤C:=by dsimp only [C];linarith only [Fp.le,mul_nonneg Up.le (show 0≤1+3*S^3+1/c^4 by positivity),Sn]
    exact unit.trans (one.trans (mul_le_mul cmajor (le_add_of_nonneg_left qd) (sq_nonneg _) Cp.le))

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 8. Reflected coordinates and the absolute maximum -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {k l n p:ℕ}

theorem scaled_faces {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K)
    (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d:ℝ},curve A s∈Icc η (1-η)→0≤d→
    ∀(f:Rows k p→ℝ), (∀Q:ProbabilityMeasure (Vec p),fourthClass Q (expanded M η)→Charge (sample Q k) f d)→
    (sample P (k+l)).real {x|Hit x s (f (halves k l x).1 / rootDim p)}≤
      C*(d+(rate (k+l) p)^2):=by
  let e:=η/2
  have ep':0<e:=by dsimp [e];positivity
  have eu':e<1:=by dsimp [e];linarith
  obtain ⟨C,cp,h⟩:=central_faces up r0 r1 Mn Kp ep' eu' zero_lt_one
  refine ⟨3*C,by positivity,?_⟩
  intro k l p _ _ _ _ bk bl P κ A data gap fac s d central dn f hf
  let n:=k+l
  let m:=sqrt (n:ℝ)
  let D:=logSize n p
  let H:=1*m/sqrt D
  let S:=gaussianSaddleCap e
  have sn:0≤S:=sqrt_nonneg _
  have a:=Move.central_abs A ep central
  have pn:=root_pos p
  let v:=1/rootDim p
  have vp:0<v:=one_div_pos.mpr pn
  have std:fourthClass P (expanded M η):=by
    intro j;refine ⟨(data.1 j).2.2.1,(data.1 j).2.2.2.trans ?_⟩
    exact le_mul_of_one_le_left Mn (one_le_exp_iff.mpr (show 0≤2*S by positivity))
  have c₁:=(hf P std).mul vp.le
  let g:=fun y:Rows l p=>(0:ℝ)
  have ag:=h bk bl P A data gap fac a.1 a.2 (mul_nonneg vp.le dn) (fun y=>v*f y) g
    c₁.meas measurable_const c₁.nn (fun _=>le_rfl) c₁.int (integrable_const _)
    (by simpa only [g,integral_zero,add_zero] using c₁.est)
  have tilted (j:Fin p):Charge (tiltedRows P k (s/m) H j) (fun y=>v*f y) (v*d):=by
    have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
    have mp:0<m:=sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)
    let G:=fun x:Vec p=>s/m*cut H (x j)
    have gm:Measurable G:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
    have cap(x):|G x|≤S:=by
      have h₁:|s|≤S*sqrt D:=gaussian_central_absolute P A data fac ep' eu' a
      dsimp only [G];rw [abs_mul,abs_div,abs_of_pos mp]
      apply (mul_le_mul (div_le_div_of_nonneg_right h₁ mp.le)
        (abs_cut_cap (by unfold H;positivity) _) (abs_nonneg _) (by positivity)).trans_eq
      dsimp only [H];field_simp
    have eq:tiltedRows P k (s/m) H j=sample (rowTilt P G gm cap) k:=sample_tilt_eq P G gm cap _
    rw [eq];exact (hf _ (fun i=>tilted_fourth P data i G gm cap)).mul vp.le
  have pr:=ag (by
    intro _ j
    letI:=tilted_probability P l (s/m) H j (by unfold H;positivity)
    have t:=tilted j
    refine ⟨t.int,?_,?_⟩
    · change Integrable g (tiltedRows P l (s/m) H j)
      exact integrable_const _
    · simpa only [g,integral_zero,add_zero] using t.est)
  apply le_trans (measureReal_mono ?_) (pr.trans ?_)
  · intro x hx
    change Hit x s (v*f (halves k l x).1+0)
    rwa [add_zero,show v=1/rootDim p from rfl,one_div,inv_mul_eq_div]
  · have z:=mul_le_mul_of_nonneg_right (root_comparison p) (mul_nonneg vp.le dn)
    have z':(1+sqrt (2*log p))*(v*d)≤3*d:=z.trans_eq (by dsimp only [v];field_simp;ring)
    apply (mul_le_mul_of_nonneg_left (add_le_add_right z' _) cp.le).trans
    nlinarith only [mul_nonneg cp.le (sq_nonneg (rate (k+l) p))]

/-- The two common signs describe the two sides of the observed cube. -/
def box (x:Rows n p) (s:ℝ) : Prop :=
  (∀ j, tangentColumn s j x ≤ s) ∧ (∀ j, tangentColumn s j (rows (negs p) x) ≤ s)

def cross [NeZero p] (x:Rows n p) (s w:ℝ) : Prop :=
  s-w ≤ maximum .absolute x ∧ box x (s+w)

theorem on_side [NeZero p] (x : Rows n p) {s w:ℝ}
    (lo : s-w ≤ score x) (hi : ∀j, tangentColumn (s+w) j x ≤ s+w) : Hit x s w := by
  obtain ⟨j,_,eq⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p)) (column x)
  change score x = column x j at eq
  exact ⟨j, by linarith only [lo,eq], hi j⟩

theorem absolute_faces {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K)
    (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d:ℝ},curve A s∈Icc η (1-η)→0≤d→
    ∀(f:Rows k p→ℝ), (∀Q:ProbabilityMeasure (Vec p),fourthClass Q (expanded M η)→Charge (sample Q k) f d)→
    (∀x,f (rows (negs p) x)=f x)→
    (sample P (k+l)).real {x|cross x s (f (halves k l x).1 / rootDim p)}≤
      C*(d+(rate (k+l) p)^2):=by
  obtain ⟨C,cp,h⟩:=scaled_faces up r0 r1 Mn Kp ep eu
  refine ⟨2*C,by positivity,?_⟩
  intro k l p _ _ _ _ bk bl P κ A data gap fac s d central dn f hf inv
  let E:Set (Rows (k+l) p):={x|Hit x s (f (halves k l x).1 / rootDim p)}
  let z:=negs p
  have incl:{x:Rows (k+l) p|cross x s (f (halves k l x).1 / rootDim p)}⊆E∪rows z ⁻¹' E:=by
    rintro x ⟨lo,h₁,h₂⟩
    rcases either_max x with l₁|l₂
    · rw [l₁] at lo;exact Or.inl (on_side x lo h₁)
    · right;rw [l₂] at lo
      change Hit (rows (negs p) x) s (f (rows (negs p) (halves k l x).1) / rootDim p)
      rw [inv]
      exact on_side _ lo h₂
  have v:=h bk bl P A data gap fac central dn f hf
  have h' : curve (factor z A) s∈Icc η (1-η):=by rwa [curve_eq]
  have w:=h bk bl (law z P) (factor z A) (rotated _ P data) (rotate_gap z gap) (factor_ok _ fac) h' dn f hf
  have pull:(sample P (k+l)).real (rows z ⁻¹' E)≤(sample (law z P) (k+l)).real E:=
    ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law z P (k+l)).measure_preimage_le _)
  apply ((measureReal_mono incl).trans (measureReal_union_le ..)).trans
  exact (add_le_add v (pull.trans w)).trans_eq (by ring)

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 9. Comparing events at random thresholds -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum maximum_le_iff)
variable {n p:ℕ}

theorem mono_tangent (x : Rows n p) (j : Fin p) {t u : ℝ}
    (le : t ≤ u) (pass : tangentColumn t j x ≤ t) : tangentColumn u j x ≤ u := by
  have q : 0 ≤ coordinateEmpiricalSquare j x := by unfold coordinateEmpiricalSquare; positivity
  unfold tangentColumn at pass ⊢
  nlinarith only [pass, le, mul_nonneg (sub_nonneg.mpr le) q]

theorem box_mono (x : Rows n p) {t u : ℝ} (le : t ≤ u) (h : box x t) : box x u :=
  ⟨fun j => mono_tangent _ j le (h.1 j),fun j => mono_tangent _ j le (h.2 j)⟩

theorem accepted [NeZero n] [NeZero p] (x : Rows n p) {t : ℝ} (h : maximum .absolute x ≤ t) :
    box x t := by
  have hj (j : Fin p) : |column x j| ≤ t := (maximum_le_iff .absolute x _).mp h j
  have tn : 0 ≤ t := (abs_nonneg _).trans (hj 0)
  have upper (y : Rows n p) (j : Fin p) (te : column y j ≤ t) : tangentColumn t j y ≤ t := by
    have a := (column_tangent_exact y j t (Or.inl tn)).mp te
    exact a.trans (sub_le_self _ (by positivity))
  refine ⟨fun j => upper x j ((abs_le.mp (hj j)).2),fun j => upper _ j ?_⟩
  have eq:column (rows (negs p) x) j= -column x j:=by
    simp [column,rows,negs,reflect,pm,Finset.sum_neg_distrib,neg_div]
  exact eq.trans_le (neg_le.mpr (abs_le.mp (hj j)).1)

theorem cross_mono [NeZero p] (x : Rows n p) {t w v : ℝ} (hle : w ≤ v) (h : cross x t w) :
    cross x t v := ⟨(sub_le_sub_left hle t).trans h.1,box_mono x (add_le_add_left hle _) h.2⟩

theorem cross_of_error [NeZero n] [NeZero p] (x : Rows n p) {t u w s : ℝ}
    (ht : |t-s| ≤ w) (hu : |u-s| ≤ w)
    (h : ¬(maximum .absolute x ≤ t ↔ box x u)) : cross x s w := by
  obtain ⟨t₁,t₂⟩ := abs_le.mp ht
  obtain ⟨u₁,u₂⟩ := abs_le.mp hu
  constructor
  · by_contra! f
    exact h (iff_of_true (by linarith only [f,t₁]) (accepted x (by linarith only [f,u₁])))
  · by_cases l : maximum .absolute x ≤ t
    · exact box_mono x (by linarith only [t₂]) (accepted x l)
    · have m : box x u := by by_contra m;exact h (iff_of_false l m)
      exact box_mono x (by linarith only [u₂]) m

theorem comparison [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (s : ℝ) (w t u : Rows n p → ℝ) (E : Set (Rows n p))
    (ht : ∀x∉E, |t x-s| ≤ w x) (hu : ∀x∉E, |u x-s| ≤ w x) :
    |(sample P n).real {x|maximum .absolute x ≤ t x} -
       (sample P n).real {x|box x (u x)}| ≤
      (sample P n).real E + (sample P n).real {x|cross x s (w x)} := by
  let A := {x|maximum .absolute x ≤ t x}
  let B := {x|box x (u x)}
  let D := E ∪ {x|cross x s (w x)}
  have agree (x) (hx : x ∉ D) : x∈A ↔ x∈B := by
    have ne : x ∉ E := fun h => hx (Or.inl h)
    by_contra bad; exact hx (Or.inr (cross_of_error x (ht x ne) (hu x ne) bad))
  have sub : A ⊆ B ∪ D := fun x ha => or_iff_not_imp_right.mpr fun h => (agree x h).mp ha
  have sup : B ⊆ A ∪ D := fun x hb => or_iff_not_imp_right.mpr fun h => (agree x h).mpr hb
  have bound := measureReal_union_le (μ:=sample P n) E {x|cross x s (w x)}
  change (sample P n).real D ≤ _ at bound
  have a := (measureReal_mono (μ:=sample P n) sub).trans (measureReal_union_le ..)
  have b := (measureReal_mono (μ:=sample P n) sup).trans (measureReal_union_le ..)
  change |(sample P n).real A - (sample P n).real B| ≤ _
  exact abs_le.mpr ⟨by linarith only [b,bound], by linarith only [a,bound]⟩

theorem perm_tangent (e : Equiv.Perm (Fin n)) (x : Rows n p) (j:Fin p) (t:ℝ) :
    tangentColumn t j (shuffle e x) = tangentColumn t j x := by
  unfold tangentColumn coordinateEmpiricalSquare shuffle
  rw [Equiv.sum_comp e (fun i=>x i j),Equiv.sum_comp e (fun i=>x i j^2)]

theorem perm_cross [NeZero p] (e : Equiv.Perm (Fin n)) (x : Rows n p) (s w:ℝ) :
    cross (shuffle e x) s w ↔ cross x s w := by
  unfold cross box
  rw [perm_max, show rows (negs p) (shuffle e x) = shuffle e (rows (negs p) x) from rfl]
  simp only [perm_tangent]

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 10. Discarded coordinates -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


open SelfNormalized.WildCube (curve Parameters Data)
open SelfNormalized.Experiments (maximum)
variable {p n k l h:ℕ}

theorem discarded_faces {M K η u γ c J:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K)
    (ep:0<η) (eu:η<1/2) (cp:0<c) (cu:c≤1/8) (jn:0≤J):
    ∃C:ℝ,0<C ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p],∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s,curve A s∈Icc η (1-η)→
    (sample P n).real {x|cross x s (J*(fraction c x+(rate n p)^2)/rootDim p)}≤
      C*(rate n p)^2:=by
  obtain ⟨C,cp',strip⟩:=absolute_faces up r0 r1 Mn Kp ep eu
  let U:=25*deletionConstant (expanded M η) c
  have un:0≤U:=by unfold U deletionConstant expanded;positivity
  let V:=25*J*U+J
  have vn:0≤V:=by unfold V;positivity
  let T:=25*C*(V+1)+10
  have t10:10≤T:=le_add_of_nonneg_left (by positivity)
  have tp:0<T:=by linarith
  refine ⟨T,tp,?_⟩
  intro n p _ _ P κ A data gap fac s cent
  by_cases large:1≤T*(rate n p)^2
  · exact measureReal_le_one.trans large
  have small:=not_le.mp large
  have ru:rate n p≤1:=by
    by_contra! h
    have u₁:=one_le_pow₀ (n:=2) h.le
    exact large (one_le_mul_of_one_le_of_one_le (by linarith) u₁)
  have hn:10<n:=by
    rw [rate_squared,←mul_div_assoc] at small
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have le:=le_mul_of_one_le_right tp.le (one_le_pow₀ (n:=3) (logSize_ge_one n p))
    have a:10<(n:ℝ):=by linarith only [le,t10,(div_lt_iff₀ np).mp small]
    exact_mod_cast a
  suffices aux:∀(k l:ℕ) [NeZero k] [NeZero l] [NeZero (k+l)],
      k+l≤3*k → k+l≤3*l → 2*((k+l+4)/5)≤k → rate (k+l) p≤1→
      (sample P (k+l)).real {x|cross x s (J*(fraction c x+(rate (k+l) p)^2)/rootDim p)}≤
        T*(rate (k+l) p)^2 by
    let k:=2*((n+4)/5)
    let l:=n-k
    have e:k+l=n:=by unfold l k;omega
    haveI:NeZero k:=⟨by unfold k;omega⟩
    haveI:NeZero l:=⟨by unfold l k;omega⟩
    haveI:NeZero (k+l):=⟨by omega⟩
    have z:=aux k l (by unfold k l;dsimp [k];omega) (by unfold k l;dsimp [k];omega)
      (by rw [e]) (by rwa [e])
    let claim (m:ℕ) [NeZero m]:Prop:=(sample P m).real {x|cross x s (J*(fraction c x+(rate m p)^2)/rootDim p)}≤T*(rate m p)^2
    change claim n
    change claim (k+l) at z
    simpa only [e] using z
  intro k l _ _ _ bk bl big rk
  let r:=(rate (k+l) p)^2
  have rn:0≤r:=sq_nonneg _
  let f:=fun y:Rows k p=>(25*J)*groupMass (k+l) c y+J*r
  have hf(Q:ProbabilityMeasure (Vec p))(q:fourthClass Q (expanded M η)):Charge (sample Q k) f (V*r):=by
    have z:=group_charge cp cu (Nat.le_add_right k l) bk rk Q q
    have y:=(z.mul (show 0≤25*J by positivity)).shift (mul_nonneg jn rn)
    rw [show V*r=25*J*(U*r)+J*r by dsimp only [V];ring]
    exact y
  have inv(x):f (rows (negs p) x)=f x:=by dsimp only [f];rw [group_inv]
  have cost:=strip bk bl P A data gap fac cent (mul_nonneg vn rn) f hf inv
  obtain ⟨e,cov⟩:=permutations k l big
  let E:Set (Rows (k+l) p):={x|cross x s (f (halves k l x).1/rootDim p)}
  let N:=fun a:Blocks=>shuffle (e a) ⁻¹' E
  have sub:{x:Rows (k+l) p|cross x s (J*(fraction c x+r)/rootDim p)} ⊆⋃a,N a:=by
    intro x hx
    obtain ⟨a,hi⟩:=find_group e cov x c
    apply Set.mem_iUnion.mpr;refine ⟨a,?_⟩
    change cross (shuffle (e a) x) s (f (batch e a x)/rootDim p)
    rw [perm_cross];dsimp only [f]
    exact cross_mono _ (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (add_le_add_right hi r) jn).trans_eq (by ring)) (root_pos p).le) hx
  have each(a): (sample P (k+l)).real (N a)≤C*(V*r+r):=by
    have u:(sample P (k+l)).real (N a)≤(sample P (k+l)).real E:=
      ENNReal.toReal_mono (measure_ne_top _ _) ((perm_law P (e a)).measure_preimage_le _)
    exact u.trans cost
  have all:=((measureReal_mono (μ:=sample P (k+l)) sub).trans (measureReal_iUnion_fintype_le N)).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _=>each i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at all
  apply all.trans;norm_num
  change _≤T*r;dsimp only [T];linarith only [rn]

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 11. Bounds with a random radius -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


open SelfNormalized.WildCube (curve Parameters Data)
open SelfNormalized.Experiments (maximum)
variable {p n k l h:ℕ}

open EvenFit
theorem charged_face {M U η u γ z:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (zn:0≤z) (V:ℝ):
    ∃C:ℝ,0<C ∧
    ∀{h l p:ℕ} [NeZero h] [NeZero l] [NeZero (h+l)] [NeZero p],
    h+l≤3*h → h+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    (sample P (h+l)).real {x|Hit x s (2 * allWidth (h+l) P A s z V x / rootDim p)} ≤ C * rate (h+l) p^2 := by
  obtain ⟨L,lp,bnd⟩:=central_faces up r0 r1 mn kp (by positivity:0<η/2) (by linarith:η/2<1) zero_lt_one
  let b:=totalCost M U η z V
  have bp:0≤b:=total_nn_cost mn _ _ _ _
  refine ⟨L*(12*b+1),by positivity,?_⟩
  intro h l p _ _ _ _ h1 h2 P κ A data gap fac s central
  let r:=rate (h+l) p
  let f:=fun {m:ℕ}=>allWidth (h+l) P A s z V (h:=m)
  let v:=2/rootDim p
  have pn:=root_pos p
  have vp:0<v:=div_pos (by norm_num) pn
  have f₁:=total_estimate h1 data fac kp ep eu zn central mn V
  have f₂:=total_estimate h2 data fac kp ep eu zn central mn V
  have a:=Move.central_abs A ep central
  have c₁:=f₁.1.mul vp.le
  have c₂:=f₂.1.mul vp.le
  let d:=v*(b*r^2)+v*(b*r^2)
  have dn:0≤d:=by unfold d;positivity
  have q:=bnd h1 h2 P A data gap fac a.1 a.2 dn (fun y=>v*f y) (fun y=>v*f y)
    c₁.meas c₂.meas c₁.nn c₂.nn c₁.int c₂.int (add_le_add c₁.est c₂.est)
    (fun _ j=>by
       have q₁:=(f₁.2 j).mul vp.le
       have q₂:=(f₂.2 j).mul vp.le
       exact ⟨q₁.int,q₂.int,add_le_add q₁.est q₂.est⟩)
  apply le_trans (measureReal_mono ?_) (q.trans ?_)
  · intro x hx
    obtain ⟨j,hj⟩:=hx
    refine ⟨j,hj.mono ?_⟩
    dsimp only
    rw [←mul_add,show v=2/rootDim p from rfl,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (split_total zn P A s V x) (by norm_num)) pn.le
  · have q':(1+sqrt (2*log p))*d≤12*b*r^2:=by
      refine (mul_le_mul_of_nonneg_right (root_comparison p) dn).trans_eq ?_
      dsimp [v,d];field_simp;ring
    exact (mul_le_mul_of_nonneg_left (add_le_add_right q' (r^2)) lp.le).trans_eq (by unfold r;ring)

theorem charged_cube {M U η u γ z:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (zn:0≤z) (V:ℝ):
    ∃C:ℝ,0<C ∧
    ∀{h l p:ℕ} [NeZero h] [NeZero l] [NeZero (h+l)] [NeZero p],
    h+l≤3*h → h+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    (sample P (h+l)).real {x|cross x s (2 * allWidth (h+l) P A s z V x / rootDim p)} ≤ C * rate (h+l) p^2 := by
  obtain ⟨L,lp,bnd⟩:=charged_face up r0 r1 mn kp ep eu zn V
  refine ⟨2*L,by positivity,?_⟩
  intro h l p _ _ _ _ h1 h2 P κ A data gap fac s central
  let b:=negs p
  let E:=fun Q:ProbabilityMeasure (Vec p)=>{x:Rows (h+l) p|
    Hit x s (2 * allWidth (h+l) Q A s z V x / rootDim p)}
  have incl:{x:Rows (h+l) p | cross x s (2 * allWidth (h+l) P A s z V x / rootDim p)}
      ⊆ E P ∪ rows b ⁻¹' E (law b P):=by
    rintro x ⟨lo,h₁,h₂⟩
    rcases either_max x with ll|rr
    · rw [ll] at lo;exact Or.inl (on_side x lo h₁)
    · right;rw [rr] at lo
      change Hit (rows b x) s (2 * allWidth (h+l) (law b P) A s z V (rows b x) / rootDim p)
      rw [neg_total]
      exact on_side _ lo h₂
  have hP:=bnd h1 h2 P A data gap fac s central
  have hQ:=bnd h1 h2 (law b P) A (rotated b P data) (rotate_gap b gap)
    (fun i j=>(fac i j).trans (neg_corr P i j).symm) s central
  have pull:(sample P (h+l)).real (rows b ⁻¹' E (law b P))≤(sample (law b P) (h+l)).real (E (law b P)):=
    ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law b P (h+l)).measure_preimage_le _)
  exact ((measureReal_mono incl).trans (measureReal_union_le ..)).trans
    ((add_le_add hP (pull.trans hQ)).trans_eq (by ring))

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 12. Charging the transform errors -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


open SelfNormalized.WildCube (curve Parameters Data)
open SelfNormalized.Experiments (maximum)
open EvenFit
variable {n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z c:ℝ}

theorem all_faces (h:Parameters ν B η β M κ U u γ) (zn:0≤z) (V:ℝ):
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    (sample P n).real {x|cross x s (2 * allWidth n P A s z V x / rootDim p)} ≤ L * rate n p^2 := by
  obtain ⟨L,lp,b⟩:=charged_cube h.freq_pos h.gap_lo h.gap_hi h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt zn V
  refine ⟨L+1,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  by_cases nn:2≤n
  · let a:=n/2
    let l:=n-a
    have al:a+l=n:=by unfold l a;omega
    haveI:NeZero a:=⟨by unfold a;omega⟩
    haveI:NeZero l:=⟨by unfold l a;omega⟩
    haveI:NeZero (a+l):=⟨by omega⟩
    have e:=b (h:=a) (l:=l) (by unfold l a;omega) (by unfold l a;omega) P A
      (Move.design data) (single_gap zero_lt_one data) fac s central
    rw [al] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  · have z0:(1:ℝ)≤rate n p^2:=by
      rw [rate_sq]
      have eq:(n:ℝ)=1:=by exact_mod_cast (show n=1 by have := NeZero.pos n;omega)
      rw [eq,div_one];exact one_le_pow₀ (logSize_ge_one ..)
    exact (measureReal_le_one).trans (z0.trans (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_left lp.le)))


/-- The unnormalized error of the fitted Fourier integrand, summed over
all subsets. There is no truncation in the set of coordinate blocks. -/
theorem summed_error_le [NeZero n] [NeZero p]
    (h:Parameters ν B η β M κ U u γ) (zn:0≤z)
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (data:Data 1 M κ U u γ n P) (V s:ℝ) (x:Rows n p) :
    errorSum ν P A B V s z x ≤ allWidth n P A s z V x := by
  have w := h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn:0≤B:=by
    obtain ⟨x,hx⟩:=w.2.1.exists
    exact (abs_nonneg _).trans hx
  have e:=fun J=>errors_le (Move.design data) wt bn V J x
  exact sum_le_sum fun J _=>mul_le_mul_of_nonneg_left (csSup_le
      (show (errors ν P B V J x).Nonempty from ⟨0,Or.inl rfl⟩) (e J)) (weight_nn zn A s J)

def totalRadius [NeZero p] (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (B V s z c J : ℝ) (x : Rows n p) :=
  (errorSum ν P A B V s z x + J * (fraction c x + rate n p^2)) / rootDim p

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 13. Joint comparison including denominator curvature -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve Parameters Data fitted signedError)
open SelfNormalized.Experiments (maximum)
open EvenFit
variable {n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z c:ℝ}

/-- Joint price for curvature of the denominator, omitted coordinates and
the imaginary-frequency errors. Both thresholds may depend on every row. -/
theorem combined (h:Parameters ν B η β M κ U u γ) (zn:0≤z)
    {J:ℝ} (cp:0<c) (cu:c≤1/8) (jn:0≤J) (V:ℝ) :
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    (sample P n).real {x|cross x s (totalRadius ν P A B V s z c J x)} ≤
      L * (logSize n p^3 / n) := by
  obtain ⟨L₁,l₁,h₁⟩ := all_faces h zn V
  obtain ⟨L₂,l₂,h₂⟩ := discarded_faces h.freq_pos h.gap_lo h.gap_hi h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt cp cu (show 0 ≤ 2*J by positivity)
  refine ⟨L₁+L₂,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  have a := h₁ n p P A data fac s central
  have b := h₂ n p P A (Move.design data) (single_gap zero_lt_one data) fac s central
  rw [←rate_sq]
  rw [add_mul]
  apply le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans (add_le_add a b))
  intro x hx
  have pn := (root_pos p).le
  let d := J * (fraction c x + rate n p^2)
  let r := errorSum ν P A B V s z x
  rcases le_total r d with rd|dr
  · right; apply cross_mono _ _ hx
    unfold totalRadius
    apply div_le_div_of_nonneg_right _ pn
    unfold d r at rd
    linarith only [rd]
  · left; apply cross_mono _ _ hx
    unfold totalRadius
    apply div_le_div_of_nonneg_right _ pn
    have w := summed_error_le h zn P A data V s x
    unfold d r at dr
    linarith only [w,dr]

theorem radius_nn [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    {J:ℝ} (zn:0≤z) (jn:0≤J) (V s:ℝ) (x:Rows n p) :
    0 ≤ totalRadius ν P A B V s z c J x := by
  refine div_nonneg (add_nonneg ?_ (mul_nonneg jn (add_nonneg ?_ (sq_nonneg _)))) (root_pos p).le
  · unfold errorSum
    refine sum_nonneg fun T _ => mul_nonneg (weight_nn zn A s T) ?_
    have ne : 0 ∈ errors ν P B V T x := Or.inl rfl
    by_cases bd : BddAbove (errors ν P B V T x)
    · exact le_csSup bd ne
    · rw [Real.sSup_of_not_bddAbove bd]
  · unfold fraction; positivity

/-- A two-threshold comparison for the actual observed random vector.
In particular, the two thresholds may coincide with the central radius,
in which case the assertion needs no localization estimate. -/
theorem moving (h:Parameters ν B η β M κ U u γ) (zn:0≤z)
    {J:ℝ} (cp:0<c) (cu:c≤1/8) (jn:0≤J) (V:ℝ) :
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∀t v : Rows n p → ℝ,
    |(sample P n).real {x|maximum .absolute x ≤ t x} - (sample P n).real {x|box x (v x)}| ≤
      (sample P n).real {x|totalRadius ν P A B V s z c J x < max |t x-s| |v x-s|} +
      L * (logSize n p^3 / n) := by
  obtain ⟨L,lp,q⟩ := combined h zn cp cu jn V
  refine ⟨L,lp,?_⟩
  intro n p _ _ P A data fac s central t v
  let w:Rows n p → ℝ := totalRadius ν P A B V s z c J
  let E:Set (Rows n p) := {x|w x < max |t x-s| |v x-s|}
  have pr:=comparison P s w t v E (fun x hx=>(le_max_left ..).trans (le_of_not_gt hx))
    (fun x hx=>(le_max_right ..).trans (le_of_not_gt hx))
  exact pr.trans (add_le_add le_rfl (q n p P A data fac s central))

/-- At every deterministic central level the replacement of the nonlinear
observed cube by its tangent cube costs at most C D³/n. -/
theorem observed (h:Parameters ν B η β M κ U u γ) :
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    |(sample P n).real {x|maximum .absolute x ≤ s} - (sample P n).real {x|box x s}| ≤
      L * (logSize n p^3 / n) := by
  obtain ⟨L,lp,q⟩ := combined h (le_refl (0:ℝ)) (show 0 < (1:ℝ)/8 by norm_num)
    le_rfl (le_refl (0:ℝ)) 0
  refine ⟨L,lp,?_⟩
  intro n p _ _ P A data fac s central
  let w:Rows n p → ℝ := totalRadius ν P A B 0 s 0 (1/8) 0
  have z(x):|s-s| ≤ w x := by
    rw [sub_self,abs_zero];exact radius_nn P A le_rfl le_rfl _ _ x
  have e:=comparison P s w (fun _=>s) (fun _=>s) ∅ (fun x _=>z x) (fun x _=>z x)
  rw [measureReal_empty,zero_add] at e
  exact e.trans (q n p P A data fac s central)

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 14. Signed expansion at the actual left quantile -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve Parameters Data fitted signedError)
open SelfNormalized.Experiments (maximum)
open EvenFit
variable {n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z c:ℝ}
open SelfNormalized.WildCube (relaxed reference_level rankRejection reject_iff)
open SelfNormalized.ShortBand (nearLevel nearCross at_half plus minus)
open SelfNormalized.EmpiricalCube (factorRadius)

/-- Two strictly separated events. Their randomized decision is evaluated
by testing the conditional CDF at rational arguments below the observed
maximum. No continuity of the inverse is used. -/
def separated [NeZero p] (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (a d:ℝ) (w:Rows n p→ℝ) :=
  let s:=factorRadius A a
  let E:=nearLevel (n:=n) ν A a d
  let R:=rankRejection ν a n p
  (sample P n).real ({x| ¬ box x (s+w x) ∧ x ∉ R} ∩ E) -
    (sample P n).real ({x| x ∈ R ∧ maximum .absolute x < s-w x} ∩ E)

theorem price_separation [NeZero n] [NeZero p] (ν:ProbabilityMeasure ℝ)
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    {a:ℝ} (ap:0<a) (au:a≤1) (d:ℝ) (w:Rows n p→ℝ) (wn:∀x,0≤w x) :
    |nearCross ν n P A a d - separated ν P A a d w| ≤
      (sample P n).real {x|cross x (factorRadius A a) (w x)} := by
  let s:=factorRadius A a
  let E:=nearLevel (n:=n) ν A a d
  let R:=rankRejection ν a n p
  let H:={x|cross x s (w x)}
  let L:={x| ¬ box x (s+w x) ∧ x ∉ R} ∩ E
  let U:={x| x ∈ R ∧ maximum .absolute x < s-w x} ∩ E
  let X:=plus ν a s ∩ E
  let Y:=minus ν a s ∩ E
  let μ:=sample P n
  have eq(x:Rows n p):fitted ν a x < maximum .absolute x ↔ x ∈ R := by
    rw [←not_le];exact reject_iff ν x ap au
  have px:L⊆X:=by
    rintro x ⟨⟨b,r⟩,e⟩
    refine ⟨⟨lt_of_not_ge (fun h=>b (accepted x (h.trans (le_add_of_nonneg_right (wn x))))),?_⟩,e⟩
    exact le_of_not_gt (fun bad=>r ((eq x).mp bad))
  have mx:U⊆Y:=by
    rintro x ⟨⟨r,l⟩,e⟩
    exact ⟨⟨(eq x).mpr r,l.le.trans (sub_le_self s (wn x))⟩,e⟩
  have up:X⊆L∪H:=by
    rintro x ⟨⟨l,q⟩,e⟩
    by_cases b:box x (s+w x)
    · exact Or.inr ⟨(sub_le_self s (wn x)).trans l.le,b⟩
    exact Or.inl ⟨⟨b,fun r=>not_lt_of_ge q ((eq x).mpr r)⟩,e⟩
  have um:Y⊆U∪H:=by
    rintro x ⟨⟨q,l⟩,e⟩
    rcases lt_or_ge (maximum .absolute x) (s-w x) with b|b
    · exact Or.inl ⟨⟨(eq x).mp q,b⟩,e⟩
    exact Or.inr ⟨b,accepted x (l.trans (le_add_of_nonneg_right (wn x)))⟩
  have f:μ.real X≤μ.real L+μ.real H:=(measureReal_mono up).trans (measureReal_union_le ..)
  have g:μ.real Y≤μ.real U+μ.real H:=(measureReal_mono um).trans (measureReal_union_le ..)
  change |μ.real X-μ.real Y-(μ.real L-μ.real U)|≤μ.real H
  exact abs_le.mpr ⟨by linarith only [g,measureReal_mono (μ:=μ) px],
    by linarith only [f,measureReal_mono (μ:=μ) mx]⟩

/-- The contribution of the central random strip is removed at cubic
logarithmic cost without a tail assumption on the fitted quantile. -/
theorem signed_expansion (h:Parameters ν B η β M κ U u γ) (zn:0≤z)
    {J:ℝ} (cp:0<c) (cu:c≤1/8) (jn:0≤J) (V:ℝ) :
    ∃C S:ℝ,0<C ∧ 0<S ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),
    |signedError ν n P a - separated ν P A a (η/2)
       (totalRadius ν P A B V (factorRadius A a) z c J (n:=n))| ≤
      C * (relaxed n p + logSize n p^3 / n) := by
  obtain ⟨L,lp,price⟩:=combined h zn cp cu jn V
  obtain ⟨F,T,fp,tp,main⟩:=at_half h
  refine ⟨F+L,max T 1,by positivity,by positivity,?_⟩
  intro n p _ _ P A data fac a ha
  have mid:=reference_level P A data.std fac h.eta_pos ha
  have q:=price n p P A (data.restrict (le_max_right ..)) fac (factorRadius A a) (by have t : curve A (factorRadius A a)=a:=mid;rw [t];exact ha)
  have e:=main n p P A (data.restrict (le_max_left ..)) fac a ha
  have r:=price_separation ν P A (h.eta_pos.trans_le ha.1)
    (ha.2.trans (sub_le_self _ h.eta_pos.le)) (η/2) (totalRadius ν P A B V (factorRadius A a) z c J (n:=n))
    (radius_nn P A zn jn V _)
  have hn:=SelfNormalized.WildCube.relaxed_nonneg (NeZero.pos n) (NeZero.pos p)
  have rn:0≤logSize n p^3/n:=by rw [←rate_sq];positivity
  apply (abs_sub_le _ (nearCross ν n P A a (η/2)) _).trans
  exact (add_le_add e (r.trans q)).trans (by
    linarith only [mul_nonneg fp.le rn,mul_nonneg lp.le hn])

end OrdinaryWildThreeHalves.Curvature
end
end

/-! ## 15. Uniform remainder after removing the central strip -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Curvature
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve Parameters Data fitted signedError)
open SelfNormalized.Experiments (maximum)
open EvenFit
variable {n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z c:ℝ}
open SelfNormalized.WildCube (relaxed reference_level rankRejection reject_iff)
open SelfNormalized.ShortBand (nearLevel nearCross at_half plus minus)
open SelfNormalized.EmpiricalCube (factorRadius)
theorem cubic_rate (n p:ℕ) [NeZero n] [NeZero p] :
    logSize n p ^ 3 / n ≤ 4 * relaxed n p := by
  have hn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  let H:=1+log n
  let L:=1+log p
  have hh:1≤H:=le_add_of_nonneg_right (log_nonneg hn)
  have ll:1≤L:=le_add_of_nonneg_right (log_nonneg hp)
  have hn':0≤H:=zero_le_one.trans hh
  have ln':0≤L:=zero_le_one.trans ll
  have ss:0≤logSize n p:=by unfold logSize; linarith only [log_nonneg hp,log_nonneg hn]
  have se:logSize n p≤H+L:=by unfold logSize H L;linarith
  unfold relaxed SelfNormalized.Specification.ell
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply (pow_le_pow_left₀ ss se 3).trans
  change (H+L)^3 ≤ 4*(L^3+L^2*H^5)
  have h3:H^3≤H^5:=pow_le_pow_right₀ hh (by decide)
  have h4:H^5≤L^2*H^5:=le_mul_of_one_le_left (by positivity) (one_le_pow₀ ll)
  linarith only [mul_nonneg (sq_nonneg (H-L)) (add_nonneg hn' ln'),h3,h4]

/-- Uniform remainder at the rate of the fourth-moment expansion.
The two remaining probabilities are separated from the Gaussian radius
by a data-dependent gap, including the transform and deletion errors. -/
theorem separated_rate (h:Parameters ν B η β M κ U u γ) (zn:0≤z)
    {J:ℝ} (cp:0<c) (cu:c≤1/8) (jn:0≤J) (V:ℝ) :
    ∃C S:ℝ,0<C ∧ 0<S ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),
    |signedError ν n P a - separated ν P A a (η/2)
       (totalRadius ν P A B V (factorRadius A a) z c J (n:=n))| ≤
      C * relaxed n p := by
  obtain ⟨C,S,pos,sp,H⟩:=signed_expansion h zn cp cu jn V
  refine ⟨5*C,S,by positivity,sp,?_⟩
  intro n p _ _ P A data fac a ha
  apply (H n p P A data fac a ha).trans
  linarith only [mul_le_mul_of_nonneg_left (cubic_rate n p) pos.le]

end OrdinaryWildThreeHalves.Curvature
end
end
