import LinearIidStrips
open MeasureTheory Set Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification BootstrapInterpolation EmpiricalCalibration
variable {Ω:Type*} [MeasurableSpace Ω] {p:ℕ}

private theorem coord_integrable (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(mx:Measurable X)
    (x3:Integrable (fun y=>‖X y‖^3) μ)(i:Fin p):
    MemLp (fun y=>X y i) 2 μ ∧ Integrable (fun y=>|X y i|^3) μ ∧
      (∫y,|X y i|^3 ∂μ)≤∫y,‖X y‖^3 ∂μ :=by
  have co(y:Ω):|X y i|≤‖X y‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (X y) i
  have cube(y:Ω):|X y i|^3≤‖X y‖^3:=pow_le_pow_left₀ (abs_nonneg _) (co y) 3
  have xme:Measurable (fun y=>X y i):=(measurable_pi_apply _).comp mx
  have ij:Integrable (fun y=>|X y i|^3) μ:=x3.mono' (xme.abs.pow_const (3:ℕ)).aestronglyMeasurable
    (ae_of_all _ fun y=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg (X y i)) 3)] using cube y)
  refine ⟨(memLp_two_iff_integrable_sq xme.aestronglyMeasurable).2 ?_,ij,integral_mono ij x3 cube⟩
  apply ((integrable_const (μ:=μ) (1:ℝ)).add ij).mono' (xme.pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with y
  change |X y i^2|≤1+|X y i|^3
  rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
  by_cases ge:1≤|X y i|
  · linarith only [pow_le_pow_right₀ ge (by decide:2≤3)]
  · linarith only [pow_le_one₀ (abs_nonneg _) (le_of_not_ge ge) (n:=2),pow_nonneg (abs_nonneg (X y i)) 3]

/-- Pointwise unsmoothed orthant bound for the genuine iid experiments. The
moment and reservoir constants may be chosen afresh for a fitted parent.
The remaining hybrid input asks for C³ regularity of a single leave-one-out
experiment after smoothing, independently of the coverage conclusions. -/
theorem orthant_from_smoothed_hybrids (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Z:Ω→Vec p)(mx:Measurable X)(mz:Measurable Z)
    (x3:Integrable (fun y=>‖X y‖^3) μ)(z3:Integrable (fun y=>‖Z y‖^3) μ)
    (meanX:∀i,(∫y,X y i ∂μ)=0)(meanZ:∀i,(∫y,Z y i ∂μ)=0)
    (same:∀i j,(∫y,X y i*X y j ∂μ)=∫y,Z y i*Z y j ∂μ)
    {κ K:ℝ}(kp:0<κ)(var:∀i,κ≤∫y,X y i^2 ∂μ ∧ (∫y,X y i^2 ∂μ)≤K)
    (h:ℝ)(hp:0<h)(n:ℕ)(hn:1≤n)(scale:(n:ℝ)*h^2=1)
    (P G N:Measure (Vec p))[IsProbabilityMeasure P][IsProbabilityMeasure G][IsProbabilityMeasure N]
    (mp:μ.map (fun y=>h • X y)=P)(mg:μ.map (fun y=>h • Z y)=G)
    (ni:Integrable (fun y:Vec p=>‖y‖) N){A b H:ℝ}(nscale:(∫y:Vec p,‖y‖ ∂N)≤A*h)
    (bp:0≤b)(H0:0≤H)(t:Vec p)
    (cont:let f:=step N (indicatorTest (lowerBox t) (lowerBox_meas t))
      ∀j,j+1≤n→∃S:Test (Vec p),
        (∀y,|(mixed P G (n-1) j f).value y-S.value y|≤b*h^3) ∧
        ContDiff ℝ 3 S.value ∧ ∀l≤3,∀y,‖iteratedFDeriv ℝ l S.value y‖≤H) :
    let M:=(∫y,‖X y‖^3 ∂μ)+(∫y,‖Z y‖^3 ∂μ)
    let d:=2*Real.sqrt (Real.pi/(κ/4))
    |cdf (sums P n) t-cdf (sums G n) t|≤
      (2*b+H*M+2*p*d*(2*A+Real.sqrt K+16*M/κ))*h :=by
  intro M d
  have x0:0≤∫y,‖X y‖^3 ∂μ:=integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _
  have z0:0≤∫y,‖Z y‖^3 ∂μ:=integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _
  have xc:=coord_integrable μ X mx x3
  have zc:=coord_integrable μ Z mz z3
  have lc:=linear_matching μ X Z h (fun i=>(xc i).1.integrable (by norm_num)) (fun i=>(zc i).1.integrable (by norm_num))
    (fun i j=>(xc i).1.integrable_mul (xc j).1) (fun i j=>(zc i).1.integrable_mul (zc j).1)
    (fun i=>(meanX i).trans (meanZ i).symm) same
  let D:=d*(sqrt K+16*M/κ)
  have strips (Q:Measure (Vec p))(q:Q=P ∨ Q=G)(i:Fin p)(x w:ℝ)(wp:0≤w):
      (sums Q n).real {z:Vec p|abs (z i-x)≤w}≤2*d*w+D*h:=by
    rcases q with rfl|rfl
    · exact uniform_marginal_strip μ X mx _ h hp mp n scale i ((xc i).1.integrable (by norm_num)) (xc i).1.integrable_sq
        (xc i).2.1 (meanX i) kp (var i).1 (var i).2 ((xc i).2.2.trans (le_add_of_nonneg_right z0)) x w wp
    · have diag:(∫y,X y i^2 ∂μ)=∫y,Z y i^2 ∂μ:=by simpa only [pow_two] using same i i
      exact uniform_marginal_strip μ Z mz _ h hp mg n scale i ((zc i).1.integrable (by norm_num)) (zc i).1.integrable_sq
        (zc i).2.1 (meanZ i) kp ((var i).1.trans_eq diag) (diag.symm.trans_le (var i).2)
        ((zc i).2.2.trans (le_add_of_nonneg_left x0)) x w wp
  have bound:=orthant_lindeberg μ X Z mx mz h hp n hn scale P G N mp mg lc x3 z3 ni t bp H0 strips cont
  have dp:0≤d:=by dsimp only [d];positivity
  have tail:=mul_le_mul_of_nonneg_left nscale (show 0≤2*(p:ℝ)*(2*d) by positivity)
  apply bound.trans
  change (2*b+H*M)*h+2*p*(2*d*(∫y:Vec p,‖y‖ ∂N)+D*h)≤_
  dsimp only [D]
  nlinarith only [tail]
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.orthant_from_smoothed_hybrids
