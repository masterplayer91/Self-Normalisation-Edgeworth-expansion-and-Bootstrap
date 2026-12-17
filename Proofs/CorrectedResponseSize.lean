import CorrectedRowCovariance
import FittedRowJacobian
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian EmpiricalCalibration
variable {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}

theorem quadPart_center (μ:Measure Ω)(X:Ω→Vec p)(h:ℝ)(z:Ω):
    quadPart (centeredFaceCell μ X h z)=rowScatter (secondRow μ X) (X z):=by
  ext i j;simp [quadPart,centeredFaceCell,meanFaceCell,faceCell,secondRow,rowScatter]

theorem base_price_bound_uniform (p:ℕ)(b:Bool){κ Λ η A W H K:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0≤K):
    ∃C:ℝ,0≤C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    {h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(ir:∀k:ℕ,Integrable (fun w=>r w^k) μ)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H → ∀i j,
    |covFirst μ X (baseScore μ X h S a) i j|≤C*(∫w,r w^3 ∂μ):=by
  choose d B dp b0 bb using fun j:Fin (p+1)=>corrected_taylor (B:=A) (W:=W) (H:=H) p kp Lp ep eu b j
  choose V v0 vb using fun j:Fin (p+1)=>uniform_scatter_derivative (B:=A) (W:=W) (H:=H) p kp Lp ep eu b j
  let G:=∑j,(B j+V j*max W 0)
  have each(j):0≤B j+V j*max W 0:=add_nonneg (b0 _) (mul_nonneg (v0 _) (le_max_right ..))
  have gp:0≤G:=sum_nonneg (fun j _=>each j)
  have c(j):B j+V j*max W 0≤G:=single_le_sum (fun j _=>each j) (mem_univ j)
  let C:=2*G*(3+K)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro Ω _ μ _ X r mx h hp rx ir e2 mean S a T q good i j
  let Y:=centeredFaceCell μ X h
  have qc:∀w,‖quadPart (Y w)‖≤(3+K)*r w^2:=(fitted_cell_bounds μ X r mx hp k0 rx ir e2 mean).2.1
  let Q:=baseScore μ X h S a
  have measQ:Measurable Q:=by
    have ym:Measurable Y:=((faceCell_meas true h).comp mx).sub measurable_const
    have ms:Measurable (fun y:Vec (faceCount (p+1))=>quadPart y):=measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (fun j=>measurable_pi_apply _))
    exact measurable_pi_lambda _ (fun j=>(fderiv ℝ (fittedThreshold j) (S,a)).continuous.measurable.comp ((ms.comp ym).prodMk measurable_const))
  have sc(j)(w):|Q w j|≤G*((3+K)*r w^2):=by
    let E:=quadPart (Y w)
    let D:=fderiv ℝ (correctedFace b j) q
    have nm:‖putEntries E‖=‖E‖:=by simp [putEntries,Prod.norm_def]
    have dl:|D (putEntries E)|≤B j*‖E‖:=by
      exact (D.le_opNorm _).trans (by rw [nm];exact mul_le_mul_of_nonneg_right ((bb j q good).1) (norm_nonneg _))
    have tg:‖T‖≤W:=by simpa only [Metric.mem_closedBall,dist_zero_right] using good.1.2
    have moved:=vb j good E
    change |D (putEntries E)-Q w j|≤V j*‖T‖*‖E‖ at moved
    have raw:|Q w j|≤|D (putEntries E)-Q w j|+|D (putEntries E)|:=by
      simpa only [sub_zero,abs_sub_comm (Q w j)] using abs_sub_le (Q w j) (D (putEntries E)) 0
    have high:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tg.trans (le_max_left W 0)) (v0 j)) (norm_nonneg E)
    apply raw.trans
    have rhs:|D (putEntries E)-Q w j|+|D (putEntries E)|≤(B j+V j*max W 0)*‖E‖:=by linarith only [moved,dl,high]
    exact rhs.trans (mul_le_mul (c _) (qc w) (norm_nonneg _) gp)
  have meas:Measurable (fun w=>X w i*Q w j+Q w i*X w j):=by fun_prop
  let g:=fun w=>C*r w^3
  have ii:Integrable g μ:=(ir 3).const_mul _
  have bd(w):|X w i*Q w j+Q w i*X w j|≤g w:=by
    have rp:0≤r w:=zero_le_one.trans (rx w).1
    have xx(j):|X w j|≤r w:=(abs_coord _ _).trans (rx w).2
    apply (abs_add ..).trans;rw [abs_mul,abs_mul]
    have a:=mul_le_mul (xx i) (sc j w) (abs_nonneg _) rp
    have v:=mul_le_mul (sc i w) (xx j) (abs_nonneg _) (by positivity)
    dsimp only [g,C];linarith only [a,v]
  have iv:Integrable (fun w=>X w i*Q w j+Q w i*X w j) μ:=ii.mono' meas.aestronglyMeasurable (ae_of_all _ bd)
  exact (abs_integral_le_integral_abs ..).trans ((integral_mono iv.abs ii bd).trans_eq (integral_const_mul ..))


theorem base_price_bound (p:ℕ)(b:Bool){κ Λ η A W H K:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0≤K):
    ∃C:ℝ,0≤C ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)(mx:Measurable X)
    {h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(ir:∀k:ℕ,Integrable (fun w=>r w^k) μ)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)
    {S:Entries (p+1)}{a:ℝ}{T:Tensor3 (p+1)},
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ Λ η A W H → ∀i j,
    |covFirst μ X (baseScore μ X h S a) i j|≤C*(∫w,r w^3 ∂μ):=by
  obtain ⟨J,jp,run⟩:=base_price_bound_uniform p b (A:=A) (W:=W) (H:=H) kp Lp ep eu k0
  exact ⟨J,jp,fun μ _=>run μ⟩

/-- Both the square of the actual covariance change and its product with the
scaled skewness are fourth-moment errors. This remains uniform when the fitted
third and fourth moments are random and arbitrarily large. -/
theorem response_square {β h s :ℝ}(b0:0≤β)(bs:β≤1)
    {K C D a b:ℝ}
    (s2:(h*s)^2≤K*β)(small:|a+h*b|≤C*β)(first:|b|≤D*s):
    a^2≤2*(C^2+D^2*K)*β ∧ h*s*|a|≤(K/2+(C^2+D^2*K))*β:=by
  have one:β^2≤β:=by nlinarith only [mul_le_mul_of_nonneg_right bs b0]
  have r:=pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs,mul_pow] at r
  have w:=pow_le_pow_left₀ (abs_nonneg _) first 2
  rw [sq_abs,mul_pow] at w
  have we: (h*b)^2≤D^2*(K*β):=by
    have q:=mul_le_mul_of_nonneg_left w (sq_nonneg h);have p:=mul_le_mul_of_nonneg_left s2 (sq_nonneg D)
    nlinarith only [q,p]
  have y:=mul_le_mul_of_nonneg_left one (sq_nonneg C)
  have fin:a^2≤2*(C^2+D^2*K)*β:=by nlinarith only [sq_nonneg ((a+h*b)+h*b),r,we,y]
  refine ⟨fin,?_⟩
  nlinarith only [sq_nonneg (h*s-|a|),sq_abs a,fin,s2]
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.base_price_bound
#print axioms SelfNormalized.EmpiricalReservoir.response_square
