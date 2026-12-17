import SelfNormalized.Section824RunPlane
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

open SelfNormalized.Specification (liftGap)
variable {Ω : Type*} {d : ℕ} {a δ α b ρ : ℝ}

/-- Actual normalized scalar products over the requested monomial
coordinates at each retained observation. -/
def planeTransform (ν : ProbabilityMeasure ℝ) (α : ℝ) (Y : Fin d → Ω → ℝ)
    (x : Fin n → Ω) (D : Finset (Fin n)) (J K : Finset (Fin d)) (z : Plane J K) : ℂ :=
  phi (Measure.pi (fun _ : Fin n => pathMeasure ν α))
    (fun w => ∑ k,
      pathPhase (if k ∈ D then 0 else (∑ i : J,z.1 i * Y i (x k))/√(n:ℝ))
        (if k ∈ D then 0 else (∑ i : K,z.2 i * Y i (x k))/√(n:ℝ)) (w k))

theorem planeTransform_eq (ν : ProbabilityMeasure ℝ) (α : ℝ) (Y : Fin d → Ω → ℝ)
    (x : Fin n → Ω) (D : Finset (Fin n)) (J K : Finset (Fin d)) (z : Plane J K) :
    planeTransform ν α Y x D J K z =
      pathTransform ν α Y x D (fill J z.1) (fill K z.2) := by
  simp only [planeTransform,pathTransform,retained_fill]

/-- A weighted tail bound on the chosen plane with its intrinsic Lebesgue
measure. The two slots need not have the same dimension. -/
theorem integrated_plane_window {Y : Fin d → Ω → ℝ}
    {x : Fin n → Ω} (good : PathDamping Y a x) (ap : 0 < a)
    (law : ν = runOneLaw ∨ ν = runTwoLaw) (ha : α ∈ Icc (0:ℝ) 1)
    {D : Finset (Fin n)} (small : D.card ≤ 4)
    (J K : Finset (Fin d)) (δ : ℝ) (m l : ℕ)
    (g : Plane J K → ℂ) (gc : Continuous g)
    (gb : ∀ z ∈ planeWindow J K n m α δ, ‖g z‖ ≤ (n:ℝ)^l) :
    let F := fun z : Plane J K => g z * planeTransform ν α Y x D J K z
    IntegrableOn F (planeWindow J K n m α δ) ∧
    (∫ z in planeWindow J K n m α δ, ‖F z‖) ≤
      (2:ℝ)^(J.card+K.card) * ((n:ℝ)^(l+m*(J.card+K.card)) * exp (-(a*min 1 δ)*n)) := by
  intro F
  have compact := planeWindow_compact J K n m α δ
  have fc : Continuous F := by
    unfold F
    simp_rw [planeTransform_eq]
    have cc := (pathTransform_continuous ν ha Y x D).comp (plane_continuous J K)
    simp only [Function.comp_def,planeEmbedding] at cc
    exact gc.mul cc
  refine ⟨fc.continuousOn.integrableOn_compact compact,?_⟩
  let U := (n:ℝ)^l * exp (-(a*min 1 δ)*n)
  have pos : 0 ≤ U := by unfold U; positivity
  have bd (z : Plane J K) (hz : z ∈ planeWindow J K n m α δ) : ‖‖F z‖‖ ≤ U := by
    rw [Real.norm_eq_abs, abs_norm]
    unfold F U
    rw [norm_mul, planeTransform_eq]
    refine mul_le_mul (gb _ hz) ((good ν law α ha D small _ _).trans ?_)
      (norm_nonneg _) (by positivity)
    rw [exp_le_exp,plane_energy,neg_mul,neg_mul,mul_assoc,neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ ap.le
    rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg n),one_mul]
    exact min_le_min le_rfl hz.2
  have mass : volume.real (planeWindow J K n m α δ) ≤ volume.real (planeBox J K n m) :=
    measureReal_mono (fun _ hz => hz.1) (planeBox_compact J K n m).measure_lt_top.ne
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
    compact.measure_lt_top bd).trans ((mul_le_mul_of_nonneg_left mass pos).trans_eq ?_))
  rw [planeBox_volume,pow_add]
  unfold U
  ring

def PlaneRemainder (Y : Fin d → Ω → ℝ) (x : Fin n → Ω)
    (J K : Finset (Fin d)) (δ E : ℝ) (m l : ℕ) : Prop :=
  ∀ ν : ProbabilityMeasure ℝ, ν = runOneLaw ∨ ν = runTwoLaw →
    ∀ α ∈ Icc (0:ℝ) 1, ∀ D : Finset (Fin n), D.card ≤ 4 →
    ∀ g : Plane J K → ℂ, Continuous g →
      (∀ z ∈ planeWindow J K n m α δ, ‖g z‖ ≤ (n:ℝ)^l) →
      let F := fun z : Plane J K => g z * planeTransform ν α Y x D J K z
      IntegrableOn F (planeWindow J K n m α δ) ∧
        (∫ z in planeWindow J K n m α δ, ‖F z‖) ≤ E

theorem plane_of_path [NeZero n] {Y : Fin d → Ω → ℝ}
    {x : Fin n → Ω} (good : PathDamping Y a x) (ap : 0 < a)
    (J K : Finset (Fin d)) (dp : 0 < δ) (m l r : ℕ) :
    PlaneRemainder Y x J K δ
      ((2:ℝ)^(J.card+K.card)*expCost (a*min 1 δ) (l+m*(J.card+K.card)+r)/(n:ℝ)^r) m l := by
  intro ν law α ha D small g gc gb
  have h := integrated_plane_window good ap law ha small J K δ m l g gc gb
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exp_to_power (by positivity) _ _ _) (by positivity)

/-- High-frequency error on exactly the linear and quadratic monomial
slots of the two-run experiment. The integration uses only the active
coordinates of those slots. For α below one half the high region
requires high numerator frequency, with the scatter frequency arbitrary
in the polynomial box. For α at least one half it suffices that the
combined squared frequency be at least δn. -/
theorem linear_quadratic_remainder [NeZero p] (P : RowLaw p)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1)
    (dp : 0 < δ) (m l r : ℕ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ n : ℕ, ∀ [NeZero n],
      (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | ¬ PlaneRemainder (rawFeature p 4) x (degreeSlots p 1) (degreeSlots p 2)
          δ (C/(n:ℝ)^r) m l} ≤ K/(n:ℝ)^r := by
  obtain ⟨a,c,N,ap,cp,design⟩ := path_damping_design P gap bp ru
  let d := liftDim p 4
  let q := (degreeSlots p 1).card + (degreeSlots p 2).card
  let K := 1+(N:ℝ)^r + (d:ℝ)^2*2*expCost c r
  have f := expCost_pos cp r
  have g := expCost_pos (mul_pos ap (lt_min zero_lt_one dp)) (l+m*q+r)
  refine ⟨(2:ℝ)^q*expCost (a*min 1 δ) (l+m*q+r),K,by positivity,by unfold K; positivity,?_⟩
  intro n inst
  by_cases large : N ≤ n
  · have h : exp (-c*n) ≤ expCost c r/(n:ℝ)^r := by
      simpa only [pow_zero,one_mul,zero_add] using exp_to_power cp 0 r n
    have cost : (d:ℝ)^2 * (2*exp (-c*n)) ≤ K/(n:ℝ)^r := by
      rw [←mul_assoc]
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d:ℝ)^2*2)).trans ?_
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    refine le_trans (measureReal_mono ?_) ((design n large).trans cost)
    exact fun x failed good => failed (plane_of_path good ap _ _ dp m l r)
  · letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))) :=
      Measure.pi.instIsProbabilityMeasure _
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    refine measureReal_le_one.trans ((one_le_div (by positivity)).mpr ?_)
    have nn : (n:ℝ)^r ≤ (N:ℝ)^r := pow_le_pow_left₀ np.le (Nat.cast_le.mpr (le_of_not_ge large)) _
    unfold K
    exact nn.trans ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity)))

#print axioms linear_quadratic_remainder

end SelfNormalized.TwoRunBounds
end
