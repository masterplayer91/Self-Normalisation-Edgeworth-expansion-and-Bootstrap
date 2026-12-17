import CorrectedResponseSize
import RawAffineCovariance
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian
variable {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}

theorem radial_prices (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(r:Ω→ℝ)(mx:Measurable X)(mr:Measurable r)
    {h U K:ℝ}(hp:0<h)(kp:0<K)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K):
    let s:=∫w,r w^3 ∂μ;let β:=h^2*(∫w,r w^4 ∂μ)
    (∀k:ℕ,Integrable (fun w=>r w^k) μ) ∧ 0≤s ∧ 0≤β ∧ (h*s)^2≤K*β ∧ ‖thirdRow μ X‖≤s:=by
  intro s β
  have rp(w):0≤r w:=zero_le_one.trans (rx w).1
  have sp:0≤s:=integral_nonneg (fun w=>pow_nonneg (rp _) _)
  have ir(k:ℕ):Integrable (fun w=>r w^k) μ:=by
    apply (integrable_const (μ:=μ) ((U/h)^k)).mono' (mr.pow_const k).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (rp w) _)];exact pow_le_pow_left₀ (rp w) ((le_div_iff₀ hp).2 (by simpa [mul_comm] using cap w)) _)
  have be:0≤β:=mul_nonneg (sq_nonneg _) (integral_nonneg (fun w=>pow_nonneg (rp _) _))
  refine ⟨ir,sp,be,?_,?_⟩
  · dsimp only [s,β];rw [mul_pow];exact (mul_le_mul_of_nonneg_left (radial_cauchy μ r kp ir e2) (sq_nonneg h)).trans_eq (by ring)
  · apply (pi_norm_le_iff_of_nonneg sp).2;intro i;apply (pi_norm_le_iff_of_nonneg sp).2;intro j
    apply (pi_norm_le_iff_of_nonneg sp).2;intro k
    have xx(w)(j):|X w j|≤r w:=(abs_coord _ _).trans (rx w).2
    have bd(w):|X w i*X w j*X w k|≤r w^3:=by
      rw [abs_mul,abs_mul];exact (mul_le_mul (mul_le_mul (xx w i) (xx w j) (abs_nonneg _) (rp w)) (xx w k) (abs_nonneg _) (mul_nonneg (rp w) (rp w))).trans_eq (by ring)
    have ii:Integrable (fun w=>X w i*X w j*X w k) μ:=(ir 3).mono' (show Measurable (fun w=>X w i*X w j*X w k) from by fun_prop).aestronglyMeasurable (ae_of_all _ bd)
    exact (abs_integral_le_integral_abs ..).trans (integral_mono ii.abs (ir 3) bd)

/-- Joint four-moment bounds in the actual entry supremum norms. The second
inequality absorbs the covariance variation multiplying the original cubic
Edgeworth correction in the Gaussian derivative. -/
theorem matrix_response {C D K:ℝ}(c0:0≤C)(d0:0≤D)(kp:0<K):
    ∃J:ℝ,0<J ∧ ∀(A V:Entries p)(T:Tensor3 p){h s β:ℝ},0<h→0≤s→0≤β→β≤1→(h*s)^2≤K*β→
    (∀i j,|A i j+h*V i j|≤C*β)→(∀i j,|V i j|≤D*s)→(∀i j k,h*|T i j k|≤C*β)→
    ‖A‖^2≤J*β ∧ h*s*‖A‖≤J*β ∧ h*‖T‖≤J*β:=by
  let F:=2*(C^2+D^2*K)
  let J:=1+F+(K/2+C^2+D^2*K)+C
  have fp:0≤F:=by dsimp only [F];positivity
  have jp:0<J:=by dsimp only [J];positivity
  refine ⟨J,jp,?_⟩
  intro A V T h s β hp sp bp bs s2 cov bcap cubic
  have a(i j):A i j^2≤F*β ∧ h*s*|A i j|≤(K/2+(C^2+D^2*K))*β:=response_square bp bs s2 (cov i j) (bcap i j)
  have fj:F≤J:=by dsimp only [J];nlinarith only [kp.le,c0,sq_nonneg C,mul_nonneg (sq_nonneg D) kp.le]
  have kj:K/2+(C^2+D^2*K)≤J:=by dsimp only [J];linarith only [c0,fp]
  have cj:C≤J:=by dsimp only [J];nlinarith only [kp.le,fp,sq_nonneg C,mul_nonneg (sq_nonneg D) kp.le]
  constructor
  · have cap:‖A‖≤sqrt (J*β):=by
      apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2;intro i
      apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2;intro j
      rw [Real.norm_eq_abs,←sqrt_sq_eq_abs];exact sqrt_le_sqrt ((a i j).1.trans (mul_le_mul_of_nonneg_right fj bp))
    exact (pow_le_pow_left₀ (norm_nonneg _) cap 2).trans_eq (sq_sqrt (mul_nonneg jp.le bp))
  constructor
  · by_cases sn:s=0
    · simp only [sn,mul_zero,zero_mul];exact mul_nonneg jp.le bp
    have hs:0<h*s:=mul_pos hp (lt_of_le_of_ne sp (Ne.symm sn))
    rw [mul_comm (h*s),←le_div_iff₀ hs]
    have np:0≤J*β/(h*s):=by positivity
    apply (pi_norm_le_iff_of_nonneg np).2;intro i;apply (pi_norm_le_iff_of_nonneg np).2;intro j
    rw [le_div_iff₀ hs,Real.norm_eq_abs,mul_comm]
    exact (a i j).2.trans (mul_le_mul_of_nonneg_right kj bp)
  · rw [mul_comm h,←le_div_iff₀ hp]
    have np:0≤J*β/h:=by positivity
    apply (pi_norm_le_iff_of_nonneg np).2;intro i;apply (pi_norm_le_iff_of_nonneg np).2;intro j;apply (pi_norm_le_iff_of_nonneg np).2;intro k
    rw [le_div_iff₀ hp,Real.norm_eq_abs,mul_comm];exact (cubic i j k).trans (mul_le_mul_of_nonneg_right cj bp)
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.matrix_response
