import SelfNormalized.Section817FitNoise
import SelfNormalized.Section817FitUniform
import SelfNormalized.Section811EdgeNoise

/-! Removing the same smoothing noise from the signed affine Gaussian
comparison measure and the paired actual fitted tangent law. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 430000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

theorem fit_hermite_mem (m : Fin p → ℕ) : MemLp (fitHerm m) 2 (fitStd p) := by
  have hm : Measurable (fitHerm m) := Finset.measurable_prod _ (fun i _ =>
    (he_measurable _).comp (measurable_pi_apply i))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi (i : Fin p) : Integrable (fun y => he (m i) y ^ 2) (gaussianReal 0 1) := by
    refine (gauss_poly6_integrable.const_mul 10).mono'
      ((he_measurable _).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact he_sq_le _ _
  simp only [fitHerm, ←Finset.prod_pow]
  exact @Integrable.fintype_prod ℝ _ (Fin p) _ ℝ (fun i y => he (m i) y ^ 2)
    ⟨gaussianReal 0 1⟩ (inferInstanceAs (SigmaFinite (gaussianReal 0 1))) hi

theorem fit_signed_mem (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) :
    MemLp (fitSigned D Δ t) 2 (fitStd p) := by
  have h1 (u : Vec p) : MemLp (fitLinear u) 2 (fitStd p) :=
    memLp_finset_sum _ (fun i _ => (fit_hermite_mem (fitIndex i)).const_mul (u i))
  have h2 (u v : Vec p) : MemLp (fitQuadratic u v) 2 (fitStd p) :=
    memLp_finset_sum _ (fun i _ => memLp_finset_sum _ (fun j _ =>
      (fit_hermite_mem (fitIndex i + fitIndex j)).const_mul (u i*v j)))
  exact (memLp_const 1).add ((memLp_finset_sum _ (fun j _ => memLp_finset_sum _
    (fun l _ => (h2 (D j) (D l)).const_mul (Δ j l/2)))).add
      (memLp_finset_sum _ (fun j _ => (h1 (D j)).const_mul (-t*Δ j j/2))))

theorem fit_standard_law (A : Fin k → Vec p) (R : Table k)
    (diag : ∀ j, R j j = 1) (fac : ∀ j l,(∑ i,A j i*A l i) = R j l) (j : Fin k) :
    (fitStd p).map (fun w => fitFactor A w j) = gaussianReal 0 1 := by
  have hm : Measurable (fun w => fitFactor A w j) := by unfold fitFactor; fun_prop
  have e := Measure.ext_of_complexMGF_eq (μ := fitStd p) (μ' := gaussianReal 0 1)
    hm.aemeasurable aemeasurable_id (funext fun z => ?_)
  · rw [e, Measure.map_id]
  · let a : Fin k → ℂ := fun l => if l=j then z else 0
    have ee (w : Vec p) : z*(fitFactor A w j : ℂ) =
        ∑ l,a l*(fitFactor A w l:ℂ) := by simp [a]
    rw [complexMGF_id_gaussianReal]
    unfold complexMGF
    simp_rw [ee,fit_phase_eq]
    have u := (fit_unit p).transform (fitPull A a)
    simp only [Complex.ofReal_one,one_mul] at u
    rw [u,fit_pull_core A R fac]
    simp [a,ite_mul,mul_ite,diag]
    congr 1; ring

def signedRawOrthant (P : ProbabilityMeasure (Vec p)) (A : Fin k → Vec p)
    (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) (q : Vec k) :=
  ∫ w in fitFactor A ⁻¹' orthant q, fitSigned (fitDual P J A) (raw J x - pop J P) t w ∂fitStd p

def fitSignedNorm (P : ProbabilityMeasure (Vec p)) (A : Fin k → Vec p)
    (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) :=
  √(∫ w, fitSigned (fitDual P J A) (raw J x - pop J P) t w ^ 2 ∂fitStd p)

theorem fit_signed_desmooth {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (A : Fin k → Vec p) (J : Fin k → Fin p) (fac : ∀ j l,(∑ i,A j i*A l i) = pop J P j l)
    (x : Rows n p) (t : ℝ) (q : Vec k) {d : ℝ} (dp : 0 < d) {v : ℝ≥0} (hv : v ≠ 0) :
    |signedRawOrthant P A J x t q - signedOrthant P A J x t v q| ≤
      fitSignedNorm P A J x t * (√(k*(2*d/√(2*π))) + k*(v/d^2)) := by
  let D := fitDual P J A
  let Δ := raw J x - pop J P
  have sc := noise_removal (fitStd p) _ (fit_signed D Δ t).meas (fit_signed_mem D Δ t)
    (fitFactor A) (by unfold fitFactor;fun_prop) hv q dp
  refine sc.trans (mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt ?_) _)
    (sqrt_nonneg _))
  have b (j : Fin k) : (fitStd p).real {x | |fitFactor A x j - q j| ≤ d} ≤
      2*d/√(2*π) := by
    have hm : Measurable (fun w => fitFactor A w j) := by unfold fitFactor; fun_prop
    have hs : MeasurableSet {y : ℝ | |y - q j| ≤ d} :=
      measurableSet_le (((measurable_id.sub_const _).abs)) measurable_const
    have e := map_measureReal_apply hm hs (μ := fitStd p)
    rw [fit_standard_law A _ (pop_diag data J) fac] at e
    have m := gauss_strip_v (show (1:ℝ≥0) ≠ 0 by norm_num) (q j) dp.le
    rw [e] at m
    simpa using m
  simpa using sum_le_sum (s:=univ) (fun j _ => b j)


def fitNoise (k : ℕ) (a N Z : ℝ) :=
  √(k * (exp (1/2) * ((√(2*π))⁻¹ * (exp (-Z) * √(π/a)) + exp (-Z)))) +
  k*exp (-(2*Z)) + N * (√(k*(2*exp (-Z)/√(2*π))) + k*exp (-(2*Z)))

/-- Uniform retained estimate with both smoothing noises removed. The
remaining explicit term is small for Z = m k D. -/
theorem fit_unsmoothed [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c) (J : Fin k ↪ Fin p)
    (A : Fin k → Vec p) (fac : ∀ j l, (∑ i,A j i*A l i) = pop J P j l)
    (x : Rows n p) (t : ℝ) {b C L m h : ℝ} (ap : 0 < C) (m1 : 1 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (hk : k ∈ Finset.Icc 1 (truncOrder (rate n p))) (keep : ∀ j,x ∉ omittedColumn b (J j))
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (q : Vec k) (ht : ∀ j, |q j| ≤ h)
    (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * ((k:ℝ) * h^2) + k) ≤ k*(L*√(logSize n p))^2)
    (sm : width (fitV k B (L*√(logSize n p))) (pop J P) J x ≤ 1/16) :
    let z := m*k*logSize n p
    |fitRawOrthant ν J x t q - signedRawOrthant P A J x t q| ≤
      fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ k *
        width ((6*(B+1)*L)*(1+k)*√(logSize n p)) (pop J P) J x *
          gaussianOrthantMass ((blockPopulation P J)⁻¹ : Matrix (Fin k) (Fin k) ℝ) q +
       fitNoise k (fitDecay c κ) (fitSignedNorm P A J x t) z := by
  intro z
  let D := logSize n p
  let T := retFreq n k C B
  let Z := m*k*D
  have dn : 0 ≤ D := zero_le_one.trans (logSize_ge_one n p)
  have tp : 0 < T := freq_pos ap bn
  obtain ⟨k1,ku⟩ := Finset.mem_Icc.mp hk
  have k1' : 1 ≤ (k:ℝ) := by exact_mod_cast k1
  have zd : D ≤ Z := le_mul_of_one_le_left dn (one_le_mul_of_one_le_of_one_le m1 k1')
  have e := fit_freq_dominates ap.le bn (by positivity) k1 ku ru small₁
  have td : 26*k*Z ≤ fitDecay c κ*T^2 := by
    unfold Z D T; linarith only [e]
  have r := fit_freq_dominates ap.le bn (by positivity) k1 ku ru small₂
  have th : (k:ℝ)*(L*√D)^2 ≤ (T/2)^2 := by
    rw [mul_pow,sq_sqrt dn]
    have kh : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    change 4*L^2*(k:ℝ)^2*D ≤ 1*T^2 at r
    linarith only [r,mul_le_mul_of_nonneg_left kh (show 0 ≤ L^2*D by positivity)]
  have ts : |t| ≤ T/2 := by
    refine sh.trans ((sq_le_sq₀ (zero_le_one.trans hH) (by positivity)).mp ?_)
    exact (le_mul_of_one_le_left (sq_nonneg _) k1').trans th

  let v := fitVariance Z
  let d := exp (-Z)
  have n1 := fit_desmooth data wgt kp cp gap J x t (design_ok x good J hk keep) tp
    ts q (show 0 < d from exp_pos _) (fit_variance_pos Z).ne'
  have n2 := fit_signed_desmooth data A J fac x t q
    (show 0 < d from exp_pos _) (fit_variance_pos Z).ne'
  have s := fit_uniform data wgt bn kp up cp gap J A fac x t ap m1 good hk keep ru
    small₁ small₂ q ht hH sh eH sm
  have id : (fitVariance Z:ℝ)/d^2 = exp (-(2*Z)) := by
    change exp (-(4*Z))/exp (-Z)^2 = _
    rw [←Real.exp_nat_mul,←Real.exp_sub]
    congr 1; norm_num;ring
  have lim : exp (-(fitDecay c κ)*T^2) ≤ exp (-Z) := by
    have zn := dn.trans zd
    apply exp_le_exp.mpr
    linarith only [td,mul_le_mul_of_nonneg_right k1' zn,zn]
  simp only [id] at n1 n2
  have n1' := n1.trans (add_le_add_right (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_left lim _) (exp_nonneg _)) (Nat.cast_nonneg k))) _)
  have b := abs_sub_le (fitRawOrthant ν J x t q) (fitOrthant ν J x t v q)
    (signedRawOrthant P A J x t q)
  have bb := abs_sub_le (fitOrthant ν J x t v q) (signedOrthant P A J x t v q)
    (signedRawOrthant P A J x t q)
  rw [abs_sub_comm (signedOrthant ..)] at bb
  refine b.trans ((add_le_add n1' (bb.trans (add_le_add s n2))).trans_eq ?_)
  change _ = _ + fitNoise k (fitDecay c κ) (fitSignedNorm P A J x t) Z
  unfold fitNoise d
  ring

end OrdinaryWildThreeHalves.EvenFit
end
