import MovingGaussianColumn
namespace SelfNormalized.ActualOneMark
open MeasureTheory Real Filter Set ProbabilityTheory DeletedGaussianTail MarkedGaussianNoise PositiveScalar Student
open scoped Topology
noncomputable section

def score (u y:ℝ):= y^2/(sqrt (1+(u*y)^2)+1)-y
def stat {m:ℕ} (g:Fin m→ℝ) (J:ℝ):=(total g+J)/sqrt (sumsq g+J^2)

theorem crossing_identity {m:ℕ} (g:Fin m→ℝ) (J x:ℝ) (x1:1≤x) :
    x<stat g J ↔ score (x⁻¹) (x*J/sqrt (sumsq g)) < x*(selfRoot g-x) := by
  have xp:0<x:=by linarith
  by_cases zero:sumsq g=0
  · have tv:total g=0:=by
      have zs:=(Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈Finset.univ)=>sq_nonneg (g i))).mp zero
      apply Finset.sum_eq_zero;intro i hi;nlinarith [zs i hi]
    simp only [stat,selfRoot,tv,zero,add_zero,zero_add,sqrt_zero,div_zero,score,mul_zero,
      zero_pow (by decide:2≠0),sqrt_one,zero_div,sub_zero,zero_sub,sqrt_sq_eq_abs]
    have ge:J/|J|≤1:=by
      by_cases h:J=0
      · simp [h]
      · exact (div_le_one (abs_pos.mpr h)).mpr (le_abs_self _)
    constructor <;> intro hh <;> nlinarith [sq_nonneg x]
  · let R:=sqrt (sumsq g)
    have rp:0<R:=sqrt_pos.mpr (lt_of_le_of_ne (sumsq_nonneg g) (Ne.symm zero))
    let v:=J/R
    let b:=sqrt (1+v^2)
    have bp:0<b:=sqrt_pos.mpr (by positivity)
    have R2:R^2=sumsq g:=sq_sqrt (sumsq_nonneg _)
    have b2:b^2=1+v^2:=sq_sqrt (by positivity)
    have scale:sqrt (sumsq g+J^2)=R*b:=by
      rw [←sqrt_sq (mul_nonneg rp.le bp.le),mul_pow,b2,←R2]
      congr 1;dsimp only [v];field_simp
    have eqs:score x⁻¹ (x*J/R)=x*(x*(b-1)-v):=by
      have vv:x⁻¹*(x*J/R)=v:=by dsimp [v];field_simp
      unfold score;rw [vv];change _/(b+1)-_=_
      have eq:x*J/R=x*v:=by dsimp [v];ring
      rw [eq];field_simp [show b+1≠0 by linarith]
      nlinarith only [congrArg (fun z:ℝ=>x^2*z) b2]
    rw [stat,scale,lt_div_iff₀ (mul_pos rp bp),eqs,mul_lt_mul_iff_of_pos_left xp]
    change _ ↔ x*(b-1)-J/R < total g/R-x
    constructor <;> intro hh
    · have h:x*b < (total g+J)/R := (lt_div_iff₀ rp).mpr (by linarith [show x*(R*b)=x*b*R by ring])
      rw [add_div] at h;linarith
    · have h:x*b < (total g+J)/R:=by rw [add_div];linarith
      linarith [(lt_div_iff₀ rp).mp h,show x*(R*b)=x*b*R by ring]

variable {Ω:ℕ→Type*} [∀n,MeasurableSpace (Ω n)] {μ:∀n,Measure (Ω n)} [∀n,IsProbabilityMeasure (μ n)]

/-- Actual sampling probability after one entry receives a fixed signed mark.
The Gaussian noise in that entry and the random denominator are retained. -/
theorem tail (m:ℕ→ℕ) (x:ℕ→ℝ) (a:ℝ) (hm:Tendsto m atTop atTop) (hx:Tendsto x atTop atTop)
    (big:Tendsto (fun n=>(m n:ℝ)/(x n)^4) atTop atTop) (g:∀n,Ω n→Fin (m n)→ℝ) (Z:∀n,Ω n→ℝ)
    (hg:∀n,MeasurePreserving (g n) (μ n) (iidNormal (m n)))
    (hz:∀n,MeasurePreserving (Z n) (μ n) (gaussianReal 0 1)) :
    Tendsto (fun n=>(μ n).real {ω| x n<stat (g n ω) (Z n ω+a*sqrt (m n)/x n)}/Q (x n))
      atTop (𝓝 (exp (a-a^2/2))) := by
  let qq:= fun n => Q (x n)
  have qp(n):0<qq n:=CriticalProducts.gaussian_survival_pos _
  let W:=fun n (ω:Ω n)=>sumsq (g n ω)/(m n:ℝ)
  let E:=fun n (ω:Ω n)=>x n*Z n ω/sqrt (m n)
  let Y:=fun n (ω:Ω n)=>(E n ω+a)/sqrt (W n ω)
  have he:RareScale.converges μ qq E 0:=entry_noise hx big Z hz
  have hw:RareScale.converges μ qq W 1:=scatter hx big g hg
  have hy:RareScale.converges μ qq Y a:=by
    let f:=fun z:ℝ×ℝ=>(z.1+a)/sqrt z.2
    have fc:ContinuousAt f (0,1):=by unfold f;fun_prop (disch:=norm_num)
    simpa [f,Y] using RareScale.map (RareScale.product qp he hw) fc
  have inv:RareScale.converges μ qq (fun n _=>(x n)⁻¹) 0:=RareScale.deterministic (tendsto_inv_atTop_zero.comp hx)
  let D:=fun n (ω:Ω n)=>score (x n)⁻¹ (Y n ω)
  have hd:RareScale.converges μ qq D (a^2/2-a):=by
    have hc:ContinuousAt (fun z:ℝ×ℝ=>score z.1 z.2) (0,a):=by unfold score;fun_prop (disch:=positivity)
    simpa [D,score,one_add_one_eq_two] using RareScale.map (RareScale.product qp inv hy) hc
  let U:=fun n (ω:Ω n)=>x n*(selfRoot (g n ω)-x n)
  have fixed(c:ℝ):Tendsto (fun n=>(μ n).real {ω|c<U n ω}/qq n) atTop (𝓝 (exp (-c))):=by
    apply (MovingGaussianColumn.shifted_tail m x c hx hm big).congr
    intro n;congr 1
    have ms:Measurable (@selfRoot (m n)):=by unfold selfRoot total sumsq;fun_prop
    exact congrArg ENNReal.toReal ((hg n).measure_preimage (measurableSet_lt measurable_const
      (measurable_const.mul (ms.sub measurable_const))).nullMeasurableSet).symm
  have h:=RareScale.crossing qp U D hd fixed
  rw [neg_sub] at h
  apply h.congr'
  filter_upwards [hx.eventually_ge_atTop 1,hm.eventually_gt_atTop 0] with n x1 mp
  have mpos:0<(m n:ℝ):=by exact_mod_cast mp
  have xpos:0<x n:=by linarith
  congr 2
  ext ω
  change score _ (Y n ω)<U n ω ↔ x n<stat (g n ω) (Z n ω+a*sqrt (m n)/x n)
  rw [crossing_identity _ _ _ x1]
  have ident:Y n ω=x n*(Z n ω+a*sqrt (m n)/x n)/sqrt (sumsq (g n ω)):=by
    dsimp [Y,E,W]
    rw [sqrt_div (sumsq_nonneg _)]
    by_cases zr:sqrt (sumsq (g n ω))=0
    · simp [zr]
    · field_simp [zr,(sqrt_pos.mpr mpos).ne',xpos.ne'] <;> ring
  rw [ident]
end
end SelfNormalized.ActualOneMark
#print axioms SelfNormalized.ActualOneMark.tail
