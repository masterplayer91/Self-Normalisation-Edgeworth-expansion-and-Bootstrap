import Self_Normalized_Bootstrap

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TiltedHalf
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CutProjection
set_option maxHeartbeats 700000

/-- Explicit concentration for the actual tilted, clipped scalar tangent from m rows,
with arbitrary real normalizing frequency h. Taking h=1/√n and m in [n/3,n]
makes the concentration coefficient uniform and the additive floor exponentially small. -/
theorem interval {p m : ℕ} (P : RowLaw p) (j : Fin p)
    {q M τ b ρ₀ ρ h : ℝ} (hm : 0<m) (mom : momentBound P q M) (hq : 2≤q) (ht : 0<τ)
    (hb : 0<b) (hρ₀ : 0≤ρ₀) (hρ0 : 0≤ρ) (hρ : ρ<1) (gap : projectedGap P 1 b ρ₀) (hh : 0<h)
    (a t x d : ℝ) (hd : 0<d)
    (budget : ρ₀+2*exp (2*exponentBound {j} τ (fun _=>h*a) (fun _=> -(h^2)*a*t/2))*
        firstMomentBound {j} M (fun _=>h*a) (fun _=> -(h^2)*a*t/2)+2*(M/τ^q)≤ρ) :
    let μ := (P:Measure (Vec p))
    let θ := cutPhase {j} τ (fun _=>h*a) (fun _=> -(h^2)*a*t/2)
    let ν := μ.withDensity (fun y=>ENNReal.ofReal (likelihood μ θ y))
    let μm := Measure.pi (fun _ : Fin m=>ν)
    let F := fun y : Fin m→Vec p => ∑ i,cutPhase {j} τ (fun _=>h) (fun _=> -(h^2)*t/2) (y i)
    let N := b^2/h^2
    let c := (m:ℝ)*((1-ρ^2)/8)/N
    μm.real {y | |F y-x|≤d} ≤ Real.exp (1/2)*((sqrt (2*π))⁻¹*(d*sqrt (π/c))+exp (-c*N)) := by
  intro μ θ ν μm F N c
  have mt := cutPhase_measurable {j} τ (fun _ : Fin p=>h*a) (fun _=> -(h^2)*a*t/2)
  have bt := cutPhase_bounded {j} ht.le (fun _ : Fin p=>h*a) (fun _=> -(h^2)*a*t/2)
  have bd : 0 ≤ exponentBound {j} τ (fun _ : Fin p=>h*a) (fun _=> -(h^2)*a*t/2) := by
    simp only [exponentBound, Finset.sum_singleton];positivity
  letI : IsProbabilityMeasure ν := (normalized_tilt μ θ mt _ bd bt).2.2.2.1
  letI : ∀ _ : Fin m, IsProbabilityMeasure ν := fun _ => inferInstance
  letI : IsProbabilityMeasure μm := Measure.pi.instIsProbabilityMeasure (fun _ : Fin m => ν)
  have fm : Measurable F := Finset.measurable_sum _ fun i _ => (cutPhase_measurable ..).comp (measurable_pi_apply i)
  let η := μm.map F
  letI : IsProbabilityMeasure η := isProbabilityMeasure_map fm.aemeasurable
  have Np : 0<N := by dsimp [N];positivity
  have c0 : 0<c := by dsimp [c];apply div_pos _ Np;apply mul_pos (by exact_mod_cast hm);apply div_pos _ (by norm_num);nlinarith [mul_pos (sub_pos.mpr hρ) (by linarith : 0<1+ρ)]
  have damp (v : ℝ) : ‖charFun η v‖ ≤ exp (-c*min (v^2) N) := by
    by_cases vz : v=0
    · simp [vz,min_eq_left Np.le]
    have hv : 0 < |v*h| := abs_pos.mpr (mul_ne_zero vz hh.ne')
    have fr : |v*h|^2≤∑ i∈({j} : Finset (Fin p)), (((fun _ : Fin p=>v*h) i)^2+((fun _ : Fin p=>v*(-(h^2)*t/2)) i)^2) := by
      simp only [Finset.sum_singleton,sq_abs];nlinarith [sq_nonneg (v*(-(h^2)*t/2))]
    have row := truncated_tilted_projection (n:=m) P {j} (Finset.singleton_nonempty _) (by simp) mom hq ht hb hρ₀ hρ gap
      (fun _=>h*a) (fun _=> -(h^2)*a*t/2) (fun _=>v*h) (fun _=>v*(-(h^2)*t/2)) |v*h| hv fr (by simpa using budget)
    change ‖SelfNormalized.Cramer.phi μm (fun y => ∑ i,cutPhase {j} τ (fun _=>v*h) (fun _=>v*(-(h^2)*t/2)) (y i))‖ ≤ _ at row
    have eq : charFun η v = SelfNormalized.Cramer.phi μm (fun y => ∑ i,cutPhase {j} τ (fun _=>v*h) (fun _=>v*(-(h^2)*t/2)) (y i)) := by
      rw [charFun_apply_real,integral_map fm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
      unfold SelfNormalized.Cramer.phi;apply integral_congr_ae;apply ae_of_all;intro y
      apply congrArg Complex.exp
      dsimp only [F];simp only [cutPhase,Finset.sum_singleton]
      push_cast;rw [Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intro i _;ring
    rw [eq];apply row.trans_eq
    apply congrArg exp
    change -(m:ℝ)*((1-ρ^2)/8)*min 1 (|v*h|^2/b^2) = -c*min (v^2) N
    rw [sq_abs];have id : (v*h)^2/b^2=v^2/N := by dsimp [N];field_simp;ring
    rw [id];dsimp only [c];rw [show min 1 (v^2/N)=(min (v^2) N)/N by rw [←min_div_div_right Np.le,div_self Np.ne',min_comm]];ring
  have result := SelfNormalized.WildFourier.interval_from_fourier_plateau η c0 damp x d hd
  have meas : MeasurableSet {y:ℝ | |y-x|≤d} := measurableSet_le (measurable_id.sub_const _).abs measurable_const
  rw [map_measureReal_apply fm meas] at result;exact result
/-- Uniform removal of the numerical tilt budget in `interval`, for the tangent
sources used in both halves. No smallness condition on x^3 / √n is used. -/
theorem face_budget {q M γ ρ₀ ρ : ℝ} (hq : 2≤q) (hm : 0≤M) (hγ : 0<γ) (hg : ρ₀<ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ {p : ℕ} (j : Fin p) {τ h a t : ℝ},
      exp (γ*D)≤τ → 0<h → τ*h*|a|≤1 → τ*h*|t|≤1 →
      ρ₀+2*exp (2*exponentBound {j} τ (fun _=>h*a) (fun _=> -(h^2)*a*t/2))*
        firstMomentBound {j} M (fun _=>h*a) (fun _=> -(h^2)*a*t/2)+2*(M/τ^q)≤ρ := by
  filter_upwards [uniform_contour_budget (C:=1) (q:=q) (by norm_num) hm hγ (by linarith) hg,
    eventually_ge_atTop (1:ℝ)] with D budget d1
  intro p j τ h a t large hp as ts
  have tp := (exp_pos (γ*D)).trans_le large
  have sc1 : τ*(∑ k∈({j} : Finset (Fin p)),|(fun _=>h*a) k|) ≤ 1*sqrt D := by
    simp only [Finset.sum_singleton,abs_mul,abs_of_pos hp,one_mul]
    rw [←mul_assoc];apply as.trans;exact Real.one_le_sqrt.mpr d1
  have sc2 : τ^2*(∑ k∈({j} : Finset (Fin p)),|(fun _=> -(h^2)*a*t/2) k|) ≤ 1 := by
    simp only [Finset.sum_singleton,abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg h),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have z := mul_le_mul as ts (show 0≤τ*h*|t| by positivity) (by norm_num : (0:ℝ)≤1)
    nlinarith
  simpa using budget {j} (fun _=>h*a) (fun _=> -(h^2)*a*t/2) τ large (by simpa using d1) sc1 sc2

end SelfNormalized.TiltedHalf
end
