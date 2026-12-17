import SelfNormalized.Section839IntActual
import SelfNormalized.Section838StripRate
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 1200000

open Set EvenFit.Moving
variable {f:Vec p→ℝ}
set_option maxHeartbeats 2500000

-- Adapted from Section821Flip and Section838StripCross. The sufficiently
-- narrow shift is used for the left-tail cutoff only, not for the
-- probability of an individual tangent flip.
def touch (x y:ℝ):Prop := (0<x ∧ y≤0) ∨ (x≤0 ∧ 0<y)

def changed (n:ℕ) (f:Vec p→ℝ) (s:ℝ) (j:Fin p) (x:Rows m p):Prop :=
  touch (component x j+shift n f x-s) (adjusted n (s/(2*√n)) j f x-s)

theorem changed_meas (fm:Measurable f) (s:ℝ) (j:Fin p):
    MeasurableSet {x:Rows m p|changed n f s j x}:=by
  have cm:Measurable (fun x:Rows m p=>component x j+shift n f x-s):=by unfold component columnNorm shift;fun_prop
  have am:Measurable (fun x:Rows m p=>adjusted n (s/(2*√n)) j f x-s):=(adjusted_meas _ _ _ fm).sub_const _
  exact ((measurableSet_lt measurable_const cm).inter (measurableSet_le am measurable_const)).union
    ((measurableSet_le cm measurable_const).inter (measurableSet_lt measurable_const am))

theorem low_touch {s t z r T:ℝ} (hs:3≤s) (rn:0≤r) (small:|z|≤1/(2*s))
    (form:T=(t+z-s)*r-s/2*(r-1)^2-z*(r-1)) (e:touch (t+z-s) T):
    s-1/s≤t:=by
  have sp:0<s:=by linarith
  have z₁:2*s*z≤1:=by
    have a:=(le_div_iff₀ (by positivity)).mp ((le_abs_self z).trans small)
    linarith
  by_contra! h
  rcases e with q|q
  · have a:=(div_lt_iff₀ sp).mp (show 1/s<s-t by linarith)
    nlinarith only [a,z₁,mul_pos sp q.1]
  · have bad:1<(s-t)*s:=(div_lt_iff₀ sp).mp (by linarith)
    have b:=mul_le_mul_of_nonneg_right bad.le rn
    have bm:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤s^2 by nlinarith) (sq_nonneg (r-1))
    nlinarith only [mul_pos sp q.2,congrArg (fun x:ℝ=>s*x) form,b,bm,z₁,sq_nonneg r]

theorem flip_column {k m n p:ℕ} {f:Vec p→ℝ} [NeZero n] (sizes:n=k+m)
    (x:Rows k p) (y:Rows m p) (j:Fin p) {s w₁ w₂ d:ℝ}
    (w1:(shift n f x)^2≤w₁) (w2:(shift n f y)^2≤w₂) (d0:0≤d) (close:changed n f s j (Fin.append x y)):
    let b:=s/(2*sqrt n)
    let v₁:=5*w₁+2*(|s|+d+1)*(squareHalf n j x)^2
    let v₂:=5*w₂+2*(|s|+d+1)*(squareHalf n j y)^2
    (3≤s → |shift n f (Fin.append x y)|≤1/(2*s) → s-1/s≤component (Fin.append x y) j) ∧
    (|adjusted n b j f x+adjusted n b j f y-s|≤v₁ ∨
    |adjusted n b j f x+adjusted n b j f y-s|≤v₂):=by
  intro b v₁ v₂
  have wn:=add_nonneg ((sq_nonneg _).trans w1) ((sq_nonneg _).trans w2)
  let e:=(∑i,(x i j)^2)+(∑i,(y i j)^2)
  let S:=(∑i,x i j)+(∑i,y i j)
  let Q:=e/n
  let a:=squareHalf n j x
  let c:=squareHalf n j y
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have en:0≤e:=add_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg _) (Finset.sum_nonneg fun i _=>sq_nonneg _)
  have qp:0≤Q:=div_nonneg en np.le
  have N:(n:ℝ)=k+m:=by exact_mod_cast sizes
  have sqsum:Q-1=a+c:=by
    simp only [a,c,squareHalf,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Q,e]
    field_simp [np.ne'];linarith only [N]
  have sums:component (Fin.append x y) j=S/sqrt e:=by
    simp only [component,columnNorm,Fin.sum_univ_add,Fin.append_left,Fin.append_right,S,e]
  have raw:component (Fin.append x y) j*sqrt Q=S/sqrt n:=by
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
      (component (Fin.append x y) j-s)*r-s/2*(r-1)^2:=by
    calc _ = S/sqrt n-s/2*(Q-1)-s:=by rw [tan]
         _ = component (Fin.append x y) j*r-s/2*(r^2-1)-s:=by rw [r2];rw [show component (Fin.append x y) j*r=S/sqrt n from raw]
         _ = _:=by ring

  let t:=component (Fin.append x y) j
  let z:=shift n f x+shift n f y
  have zz:shift n f (Fin.append x y)=z:=by
    simp only [z,shift,Fin.sum_univ_add,Fin.append_left,Fin.append_right];ring

  have sqz:z^2≤2*(w₁+w₂):=by
    unfold z;nlinarith only [w1,w2,sq_nonneg (shift n f x-shift n f y)]
  let T:=adjusted n b j f x+adjusted n b j f y-s
  have form:T=(t+z-s)*r-s/2*(r-1)^2-z*(r-1):=by
    unfold T adjusted t z
    linarith only [formula]
  have sum:adjusted n (s/(2*√n)) j f (Fin.append x y)=adjusted n b j f x+adjusted n b j f y:=by
    unfold adjusted;rw [zz]
    simp only [tangentHalf,Fin.sum_univ_add,Fin.append_left,Fin.append_right,b,z];ring
  unfold changed at close
  rw [sum,zz] at close
  change touch (t+z-s) T at close
  constructor
  · intro hs;rw [zz];exact fun h=>low_touch hs rn h form close
  have h:|T|≤|s|/2*(r-1)^2+|z| * |r-1|:=by
    have e:=abs_add_le (s/2*(r-1)^2) (z*(r-1))
    rw [abs_mul,abs_div,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_nonneg (sq_nonneg (r-1)),abs_mul] at e
    have d:=abs_le.mp e
    rcases close with c|c
    · rw [abs_of_nonpos c.2]
      rw [form,sub_sub,neg_sub]
      exact (sub_le_self _ (mul_nonneg c.1.le rn)).trans d.2
    · rw [abs_of_pos c.2]
      rw [form,sub_sub,sub_eq_add_neg]
      exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg c.1 rn)).trans (neg_le.mp d.1)
  have endcap:=mul_le_mul_of_nonneg_left quad (show 0≤(d+|s|+1)/2 by positivity)
  have ne:|z| * |r-1|≤(w₁+w₂)+1/2*(r-1)^2:=by
    nlinarith only [sq_nonneg (|z|-|r-1|),sq_abs z,sq_abs (r-1),sqz]
  have feasible: |T|≤5/2*(w₁+w₂)+(d+|s|+1)*(a^2+c^2):=by
    linarith only [h,endcap,ne,wn,mul_nonneg d0 (sq_nonneg (r-1))]
  by_cases h1:|T|≤v₁
  · exact Or.inl h1
  · apply Or.inr;change |T|≤v₂
    unfold v₁ at h1;unfold v₂;unfold a c at feasible
    linarith only [feasible,h1]


theorem flip_crossing [NeZero (k+m)] (P : ProbabilityMeasure (Vec p)) (s : ℝ)
    (j : Fin p) (fm : Measurable Y) (ep : 0 < δ) (dn : 0 ≤ d)
    (w₁ : Rows k p → ℝ) (w₂ : Rows m p → ℝ) (wm₁ : Measurable w₁) (wm₂ : Measurable w₂)
    (v₁ : ∀ x,(shift (k+m) Y x)^2 ≤ w₁ x) (v₂ : ∀ x,(shift (k+m) Y x)^2 ≤ w₂ x)
    (w₁i : Integrable w₁ (Base.sample P k)) (w₂i : Integrable w₂ (Base.sample P m))
    (w₁b : (∫x,w₁ x ∂Base.sample P k) ≤ b) (w₂b : (∫x,w₂ x ∂Base.sample P m) ≤ b)
    (q₁i : Integrable (fun x => (squareHalf (k+m) j x)^2) (Base.sample P k))
    (q₂i : Integrable (fun x => (squareHalf (k+m) j x)^2) (Base.sample P m))
    (q₁b : (∫x,(squareHalf (k+m) j x)^2 ∂Base.sample P k) ≤ C)
    (q₂b : (∫x,(squareHalf (k+m) j x)^2 ∂Base.sample P m) ≤ C) :
    let n := k+m
    let W := fun x:Rows n p => w₁ (halves k m x).1+w₂ (halves k m x).2
    let c := s/(2*√n)
    let R := fun l => profile (Base.sample P l) (adjusted n c j Y) δ
    (Base.sample P n).real {x| changed n Y s j x} ≤
      (R m+R k)*(5*b+2*(|s|+d+1)*C+δ) := by
  intro n W c R
  let u {i : ℕ} (w : Rows i p → ℝ) (x : Rows i p) :=
    5*w x+2*(|s|+d+1)*(squareHalf n j x)^2
  let E {i l:ℕ} (w:Rows i p→ℝ):Set (Rows i p×Rows l p):=
      {z| |adjusted n c j Y z.1+adjusted n c j Y z.2-s|≤u w z.1}
  have um {i : ℕ} {w : Rows i p → ℝ} (wm : Measurable w) :
      Measurable (u w) := by unfold u squareHalf;fun_prop
  have em {i l : ℕ} {w : Rows i p → ℝ} (wm : Measurable w) :
      MeasurableSet (E (l:=l) w) :=
    measurableSet_le ((((adjusted_meas n c j fm).comp measurable_fst).add
      ((adjusted_meas n c j fm).comp measurable_snd)).sub_const s).abs
      ((um wm).comp measurable_fst)
  have one {i l:ℕ} (w:Rows i p→ℝ) (wm:Measurable w)
      (v : ∀ x,(shift n Y x)^2 ≤ w x)
      (wi : Integrable w (Base.sample P i)) (wb : (∫x,w x ∂Base.sample P i) ≤ b)
      (qi : Integrable (fun x => (squareHalf n j x)^2) (Base.sample P i))
      (qb : (∫x,(squareHalf n j x)^2 ∂Base.sample P i) ≤ C) :
      ((Base.sample P i).prod (Base.sample P l)).real (E (l:=l) w) ≤
        R l*(5*b+2*(|s|+d+1)*C+δ) := by
    have ui : Integrable (u w) (Base.sample P i) := (wi.const_mul _).add (qi.const_mul _)
    have un (x) : 0 ≤ u w x := add_nonneg
      (mul_nonneg (by norm_num) ((sq_nonneg _).trans (v x)))
      (mul_nonneg (by positivity) (sq_nonneg _))
    refine profile_strip (Base.sample P i) (adjusted n c j Y) (Base.sample P l)
      (adjusted n c j Y) (u w) s ep (adjusted_meas n c j fm) (adjusted_meas n c j fm)
      (um wm) ui un ?_
    unfold u
    rw [integral_add (wi.const_mul 5) (qi.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left wb (by norm_num))
      (mul_le_mul_of_nonneg_left qb (by positivity))
  let A := (E (l:=m) w₁) ∪ Prod.swap ⁻¹' E (l:=k) w₂
  have am : MeasurableSet A := (em wm₁).union ((em wm₂).preimage measurable_swap)
  have sub : {x:Rows n p| changed n Y s j x} ⊆
      halves k m ⁻¹' A := by
    intro x hx
    have hc := flip_column (s:=s) (n:=n) rfl (halves k m x).1 (halves k m x).2 j
      (v₁ _) (v₂ _) dn
    rw [recover_halves] at hc
    rcases (hc hx).2 with h|h
    · exact Or.inl h
    · apply Or.inr
      change |adjusted n c j Y (halves k m x).2+adjusted n c j Y (halves k m x).1-s| ≤ _
      rw [add_comm]
      exact h
  apply (measureReal_mono sub).trans
  rw [(iid_halves_preserving P k m).measureReal_preimage am.nullMeasurableSet]
  apply (measureReal_union_le _ _).trans
  rw [Measure.measurePreserving_swap.measureReal_preimage (em (l:=k) wm₂).nullMeasurableSet,add_mul (R m)]
  exact add_le_add (one w₁ wm₁ v₁ w₁i w₁b q₁i q₁b) (one w₂ wm₂ v₂ w₂i w₂b q₂i q₂b)


#print axioms flip_crossing
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
