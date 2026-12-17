import SelfNormalized.Section838StripCoord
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
set_option maxHeartbeats 850000

open Set
/-- This is the deterministic quadratic decomposition in Section821Col,
using the local definition of the self-normalized column. -/
def tangentValue (b x:ℝ):ℝ:=x-b*(x^2-1)
def tangentHalf {m p:ℕ} (n:ℕ) (b:ℝ) (j:Fin p) (x:Rows m p):ℝ:=
   (∑i,tangentValue b (x i j))/sqrt n
def squareHalf {m p:ℕ} (n:ℕ) (j:Fin p) (x:Rows m p):ℝ:= (∑i,((x i j)^2-1))/n
def adjusted (n:ℕ) (b:ℝ) (j:Fin p) (f:Vec p→ℝ) (x:Rows m p):=
  tangentHalf n b j x + shift n f x
theorem adjusted_meas (n:ℕ) (b:ℝ) (j:Fin p) (fm:Measurable Y):
    Measurable (adjusted (m:=m) n b j Y):=by
  unfold adjusted tangentHalf tangentValue shift;fun_prop

theorem moved_column {k m n p:ℕ} {f:Vec p→ℝ} [NeZero n] (sizes:n=k+m)
    (x:Rows k p) (y:Rows m p) (j:Fin p) {s w₁ w₂ d:ℝ}
    (w1:(shift n f x)^2≤w₁) (w2:(shift n f y)^2≤w₂) (cap:w₁+w₂≤d) (close:|component (Fin.append x y) j+shift n f (Fin.append x y)-s|≤w₁+w₂):
    let b:=s/(2*sqrt n)
    let v₁:=5*w₁+2*(|s|+d+1)*(squareHalf n j x)^2
    let v₂:=5*w₂+2*(|s|+d+1)*(squareHalf n j y)^2
    |adjusted n b j f x+adjusted n b j f y-s|≤v₁ ∨
    |adjusted n b j f x+adjusted n b j f y-s|≤v₂:=by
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
  have d0:0≤d:=wn.trans cap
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
  rw [zz] at close
  have sqz:z^2≤2*(w₁+w₂):=by
    unfold z;nlinarith only [w1,w2,sq_nonneg (shift n f x-shift n f y)]
  let T:=adjusted n b j f x+adjusted n b j f y-s
  have form:T=(t+z-s)*r-s/2*(r-1)^2-z*(r-1):=by
    unfold T adjusted t z
    linarith only [formula]
  have h:= (abs_sub ((t+z-s)*r) (s/2*(r-1)^2))
  have hh:= (abs_sub ((t+z-s)*r-s/2*(r-1)^2) (z*(r-1)))
  rw [←form] at hh
  simp only [abs_mul,abs_div,abs_of_nonneg rn,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_of_nonneg (sq_nonneg (r-1))] at h hh
  have lc:=mul_le_mul_of_nonneg_right close rn
  change |t+z-s| *r ≤ _ at lc
  have ub:w₁+w₂ + (w₁+w₂)*(r-1)≤3/2*(w₁+w₂)+d/2*(r-1)^2:=by
    have rlow:=mul_nonneg wn (sq_nonneg (r-2))
    have cap2:=mul_le_mul_of_nonneg_right cap (sq_nonneg (r-1))
    nlinarith only [rlow,cap2]
  have endcap:=mul_le_mul_of_nonneg_left quad (show 0≤(d+|s|+1)/2 by positivity)
  have ne:|z| * |r-1|≤(w₁+w₂)+1/2*(r-1)^2:=by
    nlinarith only [sq_nonneg (|z|-|r-1|),sq_abs z,sq_abs (r-1),sqz]
  have feasible: |T|≤5/2*(w₁+w₂)+(d+|s|+1)*(a^2+c^2):=by
    linarith only [h,hh,lc,ub,endcap,ne]
  by_cases h1:|T|≤v₁
  · exact Or.inl h1
  · apply Or.inr;change |T|≤v₂
    unfold v₁ at h1;unfold v₂;unfold a c at feasible
    linarith only [feasible,h1]


/-- Conditional integration over the unused half. Adapted from
OrdinaryWildThreeHalves.lean, lines 959--989. -/
theorem half_strip {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : A → ℝ) (Y : B → ℝ) (w : A → ℝ) (s K ε : ℝ)
    (xm : Measurable X) (ym : Measurable Y) (wm : Measurable w)
    (wi : Integrable w μ) (wn : ∀ x, 0 ≤ w x) (kn : 0 ≤ K) (en : 0 ≤ ε)
    (concentration : ∀ (b d : ℝ), 0 ≤ d →
      ν {y | |Y y-b| ≤ d} ≤ ENNReal.ofReal (K*d+ε)) :
    μ.prod ν {z | |X z.1+Y z.2-s| ≤ w z.1} ≤ ENNReal.ofReal (K*(∫ x, w x ∂μ)+ε) := by
  let E := {z : A × B | |X z.1+Y z.2-s| ≤ w z.1}
  have em : MeasurableSet E := by
    exact measurableSet_le (continuous_abs.measurable.comp
      (((xm.comp measurable_fst).add (ym.comp measurable_snd)).sub measurable_const))
      (wm.comp measurable_fst)
  change μ.prod ν E ≤ _
  rw [Measure.prod_apply em]
  have integ : Integrable (fun x => K*w x+ε) μ := (wi.const_mul K).add (integrable_const _)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (K*w x+ε) ∂μ := by
      apply lintegral_mono; intro x
      have eqn : Prod.mk x ⁻¹' E = {y | |Y y-(s-X x)| ≤ w x} := by
        ext y
        change |X x+Y y-s| ≤ w x ↔ |Y y-(s-X x)| ≤ w x
        rw [show X x+Y y-s = Y y-(s-X x) by ring]
      change ν (Prod.mk x ⁻¹' E) ≤ _
      rw [eqn]; exact concentration _ _ (wn x)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal integ
        (ae_of_all μ (fun x => add_nonneg (mul_nonneg kn (wn x)) en)),
        integral_add (wi.const_mul K) (integrable_const _), integral_const_mul]
      simp



#print axioms moved_column
#print axioms half_strip
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
