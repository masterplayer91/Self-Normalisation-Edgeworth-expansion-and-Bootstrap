import Theorem43SingleEven
import SelfNormalized.Section814RQSample
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

namespace RefitGram
variable {P:ProbabilityMeasure (Vec p)}
open Section811

theorem charge_mono {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {f g:Ω→ℝ} {b:ℝ} (h:Charge μ g b) (fm:Measurable f) (fn:∀x,0≤f x) (fg:∀x,f x≤g x):
    Charge μ f b:=by
  have fi:=h.int.mono' fm.aestronglyMeasurable (ae_of_all μ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (fn x)];exact fg x)
  exact ⟨fm,fn,fi,(integral_mono fi h.int fg).trans h.est⟩

theorem charge_prod {Ω Ξ:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ:Measure Ω} {ρ:Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {f:Ω×Ξ→ℝ} {g:Ω→ℝ} {b:ℝ} (h:Charge μ g b) (fm:Measurable f) (fn:∀x,0≤f x)
    (fi:∀x,Integrable (fun y=>f (x,y)) ρ)
    (fg:∀x,(∫y,f (x,y) ∂ρ) ≤ g x):Charge (μ.prod ρ) f b:=by
  have em:Measurable (fun x=>∫y,f (x,y) ∂ρ):=fm.stronglyMeasurable.integral_prod_right'.measurable
  have est:=charge_mono h em (fun x=>integral_nonneg fun y=>fn (x,y)) fg
  have I:Integrable f (μ.prod ρ):=by
    rw [integrable_prod_iff fm.aestronglyMeasurable]
    refine ⟨ae_of_all μ fi,?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (fn _)]
    exact est.int
  exact ⟨fm,fn,I,(integral_prod f I).le.trans est.est⟩

theorem empirical [NeZero n] (P:ProbabilityMeasure (Vec p)) (f:Vec p→ℝ)
    (fm:Measurable f) (h2:Integrable (fun y=>f y^2) (P:Measure (Vec p)))
    (bd:(∫y,f y^2 ∂(P:Measure (Vec p)))≤M):
    Charge (sample P n)
      (fun x=>((∑i,f (x i))/(n:ℝ) - (∫y,f y ∂(P:Measure (Vec p))))^2) (M/n):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have h:=iid_block_fluctuation_sq P (univ:Finset (Fin n)) f fm h2
  dsimp only at h
  have eq(x:Rows n p)(c:ℝ):(∑i,(f (x i)-c))/(n:ℝ)=(∑i,f (x i))/(n:ℝ)-c:=by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp
  simp only [eq,card_univ,Fintype.card_fin] at h
  exact ⟨by fun_prop,fun _=>sq_nonneg _,h.1,h.2.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left bd np.le) (sq_nonneg _)).trans_eq (by field_simp;ring))⟩

theorem raw_charge [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p) (j l:Fin k):
    Charge (sample P n) (fun x=>(raw J x j l-pop J P j l)^2) (M/n):=by
  obtain ⟨_,i,b⟩:=cross_int data (J j) (J l)
  exact empirical P (fun y=>y (J j)*y (J l)) (by fun_prop) i b

theorem av_charge [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p) (j:Fin k):
    Charge (sample P n) (fun x=>(av J x j)^2) (1/n):=by
  simpa only [(data.1 (J j)).1,sub_zero,av] using empirical (n:=n) P
    (fun y=>y (J j)) (measurable_pi_apply _) (sqint data _) (data.1 (J j)).2.1.le

theorem mean_four [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p) (j:Fin k):
    Charge (sample P n) (fun x=>(av J x j)^4) (2*(M/n+1/n)):=by
  refine charge_mono (((raw_charge data J j j).add (av_charge data J j)).mul (by norm_num: (0:ℝ)≤2))
    (by unfold av;fun_prop) (fun _=>by positivity) ?_
  intro x
  rw [pop_diag data J]
  have e:=cross_center J x j j
  have r:0≤raw J x j j-av J x j*av J x j:=
    (sum_nonneg (s:=univ) (fun i _=>mul_self_nonneg _)).trans_eq e
  have nn:=mul_nonneg r (sq_nonneg (av J x j))
  nlinarith only [nn,sq_nonneg (av J x j ^ 2-(raw J x j j-1))]

def centeredNoise (J:Fin k→Fin p) (x:Rows n p) (j l:Fin k) (w:Vec n):ℝ:=
  ∑i,(w i^2-1)*(centeredDesign J x i j*centeredDesign J x i l)

theorem centeredNoise_estimate (wt:weightClass ν B) (J:Fin k→Fin p) (x:Rows n p) (j l:Fin k):
    Integrable (fun w=>centeredNoise J x j l w ^2) (sample ν n) ∧
    (∫w,centeredNoise J x j l w ^2 ∂sample ν n) ≤
    (B^2+1)^2*((∑i,centeredDesign J x i j^4)+(∑i,centeredDesign J x i l^4)):=by
  let m:Fin n→Measure ℝ:=fun _=>ν
  let d i:=centeredDesign J x i j*centeredDesign J x i l
  let f:Fin n→ℝ→ℝ:=fun i y=>(y^2-1)*d i
  have fm i:Measurable (f i):=by unfold f;fun_prop
  have y2:Integrable (fun y:ℝ=>y^2) (ν:Measure ℝ):=
    (integrable_const (B^2)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
      (wt.2.2.mono fun y hy=>by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y),sq_abs]
          using pow_le_pow_left₀ (abs_nonneg y) hy 2)
  have fi i:Integrable (f i) (m i):=(y2.sub (integrable_const _)).mul_const _
  have f0 i:(∫y,f i y ∂m i)=0:=by
    unfold m f
    rw [integral_mul_const,integral_sub y2 (integrable_const _)]
    simp [wt.2.1]
  let v i:=(B^2+1)^2*(centeredDesign J x i j^4+centeredDesign J x i l^4)
  have f2 i:∀ᵐ y ∂m i,‖f i y ^2‖≤v i:=by
    filter_upwards [wt.2.2] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h:y^2≤B^2:=by simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
    have ys:(y^2-1)^2 ≤ (B^2+1)^2:=by
      rw [←sq_abs (y^2-1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by nlinarith,by linarith⟩) _
    have ds:d i^2 ≤ centeredDesign J x i j^4+centeredDesign J x i l^4:=by
      unfold d;nlinarith only [sq_nonneg (centeredDesign J x i j^2-centeredDesign J x i l^2),
        sq_nonneg (centeredDesign J x i j*centeredDesign J x i l)]
    unfold f;rw [mul_pow]
    exact mul_le_mul ys ds (sq_nonneg _) (sq_nonneg _)
  have f2i i:Integrable (fun y=>f i y ^2) (m i):=(integrable_const (v i)).mono'
    ((fm i).pow_const 2).aestronglyMeasurable (f2 i)
  refine ⟨rq_sq_integrable ν f fm f2i,(pi_sq_sum_le m univ f fm fi f2i).trans ?_⟩
  simp only [f0,sum_const_zero,zero_pow (by decide:2≠0),add_zero]
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  exact (integral_mono_ae (f2i i) (integrable_const (v i))
    ((f2 i).mono fun y hy=>by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f i y))] using hy)).trans_eq
    (by simp [v,m])

theorem center4 [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p) (j:Fin k) :
    Charge (sample P n) (fun x=>∑i,centeredDesign J x i j^4) (16/n*M):=by
  let I:Fin 1→Fin p:=fun _=>J j
  have a:=fourth_mark_mean (n:=n) P I (S:=M) (fun i=>(data.1 (I i)).2.2)
  have q:Charge (sample P n) (blockFourth I) M:=
    ⟨by unfold blockFourth;fun_prop,block_nn _,a.1,by simpa using a.2⟩
  refine charge_mono (q.mul (by positivity:0≤16/(n:ℝ))) (by unfold centeredDesign;fun_prop)
    (fun _=>by positivity) ?_
  intro x
  refine (centered_fourth (fun i=>x i (J j))).trans_eq ?_
  simp [blockFourth,I]; ring

theorem noise_charge [NeZero n] (data:dataClass P M κ U) (wt:weightClass ν B)
    (J:Fin k→Fin p) (j l:Fin k):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>centeredNoise J z.1 j l z.2 ^2) ((B^2+1)^2*(16/n*M+16/n*M)):=by
  exact charge_prod (((center4 data J j).add (center4 data J l)).mul (sq_nonneg (B^2+1)))
    (by unfold centeredNoise centeredDesign;fun_prop) (fun _=>sq_nonneg _)
    (fun x=>(centeredNoise_estimate wt J x j l).1) (fun x=>(centeredNoise_estimate wt J x j l).2)

theorem refit_eq [NeZero n] (J:Fin k→Fin p) (x:Rows n p) (w:Vec n) (j l:Fin k) :
    raw J (resample x w) j l =
      centeredNoise J x j l w+raw J x j l-av J x j*av J x l:=by
  have eq(i:Fin n):resample x w i (J j)*resample x w i (J l)/n =
      w i^2*(centeredDesign J x i j*centeredDesign J x i l):=by
    unfold resample centeredDesign
    rw [div_mul_div_comm,←sq,sq_sqrt (Nat.cast_nonneg _)]
    ring
  have eq2:=cross_center J x j l
  simp only [Pi.sub_apply,outer] at eq2
  rw [show raw J (resample x w) j l = ∑i,w i^2*(centeredDesign J x i j*centeredDesign J x i l)
        by rw [raw,sum_div];exact sum_congr rfl fun i _=>eq i]
  simp only [centeredNoise,sub_mul,one_mul,sum_sub_distrib,eq2];ring

theorem lift_charge {b:ℝ} {f:Rows n p→ℝ} (h:Charge (sample P n) f b)
    (ν:ProbabilityMeasure ℝ):
    Charge ((sample P n).prod (sample ν n)) (fun z=>f z.1) b:=
  charge_prod h (h.meas.comp measurable_fst) (fun _=>h.nn _)
    (fun x=>integrable_const (f x)) (fun _=>by simp)
end RefitGram

open RefitGram
/-- Unconditional covariance fluctuation for the actual centered
wild-bootstrap array. No row independence of the resampled array is assumed. -/
theorem refit_gram (wt:weightClass ν B) (mn:0≤M):
    ∃C:ℝ, 0<C ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U → ∀(k:ℕ) (J:Fin k→Fin p) (j l:Fin k),
    Charge ((sample P n).prod (sample ν n))
      (fun z=> (raw J (resample z.1 z.2) j l-pop J P j l)^2) (C/n):=by
  refine ⟨3*((B^2+1)^2*(16*M+16*M)+(M+(2*(M+1)+2*(M+1)))), by positivity,?_⟩
  intro n p _ _ P data k J j l
  have bias:=lift_charge ((raw_charge (n:=n) data J j l).add
    ((mean_four data J j).add (mean_four data J l))) ν
  have h:=((noise_charge data wt J j l).add bias).mul (by norm_num:(0:ℝ)≤3)
  have eq: 3*((B^2+1)^2*(16*M+16*M)+(M+(2*(M+1)+2*(M+1)))) / n =
       3*((B^2+1)^2*(16/n*M+16/n*M)+(M/n+(2*(M/n+1/n)+2*(M/n+1/n)))):=by ring
  rw [eq]
  refine charge_mono h (by unfold raw resample;fun_prop) (fun _=>sq_nonneg _) ?_
  rintro ⟨x,w⟩
  dsimp only
  rw [refit_eq]
  let a:=centeredNoise J x j l w
  let b:=raw J x j l-pop J P j l
  let d:=av J x j
  let e:=av J x l
  have aux(a b d e:ℝ): (a+b-d*e)^2 ≤ 3*(a^2+(b^2+(d^4+e^4))):=by
    linarith only [sq_nonneg (a-b),sq_nonneg (a+d*e),sq_nonneg (b+d*e),
      sq_nonneg (d^2-e^2),sq_nonneg (d*e)]
  exact (le_of_eq (by unfold a b d e;ring : _=(a+b-d*e)^2)).trans (aux a b d e)

end OrdinaryWildThreeHalves.EvenFit.One
