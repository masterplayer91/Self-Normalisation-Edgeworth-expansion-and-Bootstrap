import RareScaleConvergence
namespace SelfNormalized.MarkedGaussianNoise
open MeasureTheory Real Filter Set ProbabilityTheory Student PositiveScalar DeletedGaussianTail RareScale
open GaussianRadiusConcentration
open scoped Topology
noncomputable section
variable {Ω:ℕ→Type*} [∀n,MeasurableSpace (Ω n)] {μ:∀n,Measure (Ω n)} [∀n,IsProbabilityMeasure (μ n)]
variable {x:ℕ→ℝ} {m:ℕ→ℕ}

theorem exp_exception (hx:Tendsto x atTop atTop) {C:ℝ} (c0:0≤C) {S:∀n,Set (Ω n)}
    (bound:∀ᶠ n in atTop,(μ n).real (S n) ≤ C*exp (-2*(x n)^2)) :
    negligible μ (fun n=>Q (x n)) S := by
  have xs:Tendsto (fun n=>(x n)^2) atTop atTop := (tendsto_pow_atTop (by decide:2≠0)).comp hx
  have lim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp xs).const_mul (C/(Q 1))
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall (fun n=>div_nonneg ENNReal.toReal_nonneg (CriticalProducts.gaussian_survival_pos _).le)) _ lim
  filter_upwards [bound,hx.eventually_ge_atTop 1] with n hb h1
  change (μ n).real (S n)/Q (x n) ≤ C/Q 1*exp (-(x n)^2)
  have rat:=many_deletions h1 (k:=(x n)^2) (by linarith)
  have gain:=mul_le_mul_of_nonneg_left rat (show 0≤C*exp (-2*(x n)^2) by positivity)
  rw [mul_one] at gain
  rw [div_le_iff₀ (CriticalProducts.gaussian_survival_pos _)]
  apply hb.trans (gain.trans_eq _)
  rw [show -2*x n^2= -(x n)^2+(-(x n)^2) by ring,exp_add]
  rw [exp_neg];field_simp [(CriticalProducts.gaussian_survival_pos 1).ne',(exp_pos _).ne']; unfold Q; ring

theorem scatter (hx:Tendsto x atTop atTop) (big:Tendsto (fun n=>(m n:ℝ)/(x n)^4) atTop atTop)
    (g:∀n,Ω n→Fin (m n)→ℝ) (hg:∀n,MeasurePreserving (g n) (μ n) (iidNormal (m n))) :
    converges μ (fun n=>Q (x n)) (fun n ω=>sumsq (g n ω)/(m n:ℝ)) 1 := by
  apply of_metric (fun n=>(CriticalProducts.gaussian_survival_pos _))
  intro ε ep
  let e:=min ε (1/2:ℝ)
  have epos:0<e:=lt_min ep (by norm_num)
  have e2:e≤1/2:=min_le_right ..
  have radii(c:ℝ)(cp:0<c)(c1:c≠1):
      negligible μ (fun n=>Q (x n)) (fun n=>{ω|if 1≤c then c*(m n:ℝ)≤sumsq (g n ω) else sumsq (g n ω)≤c*m n}) := by
    apply exp_exception hx zero_le_one
    have rp:=rate_pos cp c1
    filter_upwards [big.eventually_ge_atTop (2/rate c),hx.eventually_ge_atTop 1] with n hb h1
    have u : 0<x n:=by linarith
    have b:= (le_div_iff₀ (pow_pos u 4)).mp hb
    have bb:2*(x n)^4≤(m n:ℝ)*rate c:=by
      apply (div_le_iff₀ rp).mp
      calc _ = 2/rate c*(x n)^4 := by ring
           _ ≤ _ := b
    have sp:(x n)^2≤(x n)^4:=pow_le_pow_right₀ h1 (by decide)
    have me:MeasurableSet {z:Fin (m n)→ℝ|if 1≤c then c*(m n:ℝ)≤sumsq z else sumsq z≤c*m n}:=by
      have ms:Measurable (@sumsq (m n)):=by unfold sumsq;fun_prop
      by_cases cc:1≤c <;> simp only [cc,if_true,if_false] <;> first | exact measurableSet_le measurable_const ms | exact measurableSet_le ms measurable_const
    change (μ n).real ((g n) ⁻¹' {z |if 1≤c then c*(m n:ℝ)≤sumsq z else sumsq z≤c*m n}) ≤ _
    rw [measureReal_def,(hg n).measure_preimage me.nullMeasurableSet,one_mul]
    apply (radius_bound (m n) cp).trans
    exact exp_le_exp.mpr (by linarith)
  have lo:=radii (1-e) (by linarith) (by linarith)
  have hi:=radii (1+e) (by linarith) (by linarith)
  apply mono (fun n=>CriticalProducts.gaussian_survival_pos _) (union (fun n=>CriticalProducts.gaussian_survival_pos _) lo hi)
  filter_upwards [big.eventually_gt_atTop 0,hx.eventually_gt_atTop 0] with n hb hpos ω bad
  have mp:0<(m n:ℝ):=(div_pos_iff_of_pos_right (pow_pos hpos 4)).mp hb
  simp only [Set.mem_union,Set.mem_setOf_eq,if_neg (show ¬1≤1-e by linarith),if_pos (show 1≤1+e by linarith)]
  change ε≤dist (sumsq (g n ω)/(m n:ℝ)) 1 at bad
  rw [Real.dist_eq,le_abs] at bad
  have ee:e≤ε:=min_le_left ..
  rcases bad with h|h
  · right;exact (le_div_iff₀ mp).mp (by linarith)
  · left;exact (div_le_iff₀ mp).mp (by linarith)

/-- The normal noise in the exceptional entry is negligible at tail scale
when multiplied by x/sqrt(m), including on the same sample as the residual sum. -/
theorem entry_noise (hx:Tendsto x atTop atTop) (big:Tendsto (fun n=>(m n:ℝ)/(x n)^4) atTop atTop)
    (Z:∀n,Ω n→ℝ) (hZ:∀n,MeasurePreserving (Z n) (μ n) (gaussianReal 0 1)) :
    converges μ (fun n=>Q (x n)) (fun n ω=>x n*Z n ω/sqrt (m n)) 0 := by
  apply of_metric (fun n=>CriticalProducts.gaussian_survival_pos _)
  intro ε ep
  apply exp_exception hx (sqrt_nonneg 2)
  filter_upwards [big.eventually_ge_atTop (8/ε^2),hx.eventually_ge_atTop 1] with n hi h1
  have xp:0<x n:=by linarith
  have a:8/ε^2*(x n)^4≤(m n:ℝ):=(le_div_iff₀ (pow_pos xp 4)).mp hi
  have mpos:0<(m n:ℝ):=lt_of_lt_of_le (by positivity) a
  let H:= ε*sqrt (m n)/x n
  have t0:0≤H:=by dsimp [H];positivity
  have ms:MeasurableSet {z:ℝ|H^2≤z^2}:=measurableSet_le measurable_const (measurable_id.pow_const 2)
  have incl : {ω:Ω n|ε≤dist (x n*Z n ω/sqrt (m n)) 0}⊆Z n ⁻¹' {z:ℝ|H^2≤z^2}:=by
    intro ω hw
    change ε≤dist _ 0 at hw
    rw [Real.dist_eq,sub_zero,abs_div,abs_mul,abs_of_pos xp,abs_of_nonneg (sqrt_nonneg _)] at hw
    have t:= (le_div_iff₀ (sqrt_pos.mpr mpos)).mp hw
    have hh:H≤|Z n ω|:=(div_le_iff₀ xp).mpr (by linarith)
    simpa using pow_le_pow_left₀ t0 hh 2
  apply (measureReal_mono incl).trans
  rw [measureReal_def,(hZ n).measure_preimage ms.nullMeasurableSet]
  have mg:=scalar (c:=2) (by norm_num)
  norm_num at mg
  change (∫z:ℝ,exp ((1/4:ℝ)*z^2) ∂gaussianReal 0 1)=sqrt 2 at mg
  have it:Integrable (fun z:ℝ=>exp ((1/4:ℝ)*z^2)) (gaussianReal 0 1):=by
    by_contra bad
    rw [integral_undef bad] at mg;exact (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne' mg.symm
  have bound:=measure_ge_le_exp_mul_mgf (μ:=gaussianReal 0 1) (X:=fun z:ℝ=>z^2) (H^2)
    (t:=1/4) (by norm_num) it
  change _ ≤ _ * (∫z:ℝ,exp ((1/4:ℝ)*z^2) ∂gaussianReal 0 1) at bound
  rw [mg,mul_comm] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply exp_le_exp.mpr
  have hh:8*(x n)^4≤(m n:ℝ)*ε^2:=(div_le_iff₀ (sq_pos_of_pos ep)).mp (by
    calc _ = 8/ε^2*(x n)^4 := by ring
         _ ≤ _ := a)
  dsimp only [H]
  rw [div_pow,mul_pow,sq_sqrt mpos.le]
  field_simp [xp.ne']
  apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [hh]

end
end SelfNormalized.MarkedGaussianNoise
#print axioms SelfNormalized.MarkedGaussianNoise.scatter
#print axioms SelfNormalized.MarkedGaussianNoise.entry_noise
