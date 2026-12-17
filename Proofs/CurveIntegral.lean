import CurveEnvelope

/-! Derivatives under the actual restricted Gaussian integral. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Curve
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set Metric
open scoped BigOperators Topology
variable {ι : Type*} {p : ℕ} {U : ι → Set ℝ} {w : ι → ℝ} {f g : Kernel ι p}

theorem integral_step (B : ι → Set (Vec p)) (ho : ∀ i, IsOpen (U i))
    (wp : ∀ i, 0 < w i) (hf : Controlled U w f) (hg : Controlled U w g) (dg : Decays U g) :
    ∃ Q, Controlled U w Q ∧ ∀ i, ∀ t ∈ U i,
      HasDerivAt (testIntegral B f g i) (w i * testIntegral B Q g i t) t := by
  obtain ⟨df,hdf,df'⟩ := hf.diff wp
  obtain ⟨dg',hdg,dg''⟩ := hg.diff wp
  let Q := fun i t y => df i t y + f i t y * dg' i t y
  have hQ : Controlled U w Q := hdf.add (hf.mul hdg)
  refine ⟨Q,hQ,?_⟩
  intro i t ht
  obtain ⟨b,bi,b0,bd⟩ := integrable_envelope hQ dg
  obtain ⟨a,ai,_,ad⟩ := integrable_envelope hf dg
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (ho i) t ht
  let D := fun s y => w i * (Q i s y * exp (g i s y))
  let K := fun s y => f i s y * exp (g i s y)
  let μ := (volume : Measure (Vec p)).restrict (B i)
  have km (s : ℝ) : Measurable (K s) := (hf.measurable i s).mul (hg.measurable i s).exp
  have dm : Measurable (D t) := measurable_const.mul ((hQ.measurable i t).mul (hg.measurable i t).exp)
  have fi : Integrable (K t) μ :=
    (ai.mono' (km t).aestronglyMeasurable (ae_of_all _ (ad i t ht))).restrict
  have hD : ∀ᵐ y ∂μ, ∀ s ∈ ball t r, ‖D s y‖ ≤ w i * b y := by
    refine ae_of_all _ fun y s hs => ?_
    unfold D; rw [norm_mul,Real.norm_eq_abs,abs_of_pos (wp i)]
    exact mul_le_mul_of_nonneg_left (bd i s (sub hs) y) (wp i).le
  have deriv : ∀ᵐ y ∂μ, ∀ s ∈ ball t r, HasDerivAt (fun t' => K t' y) (D s y) s := by
    refine ae_of_all _ fun y s hs => ?_
    convert (df' i s (sub hs) y).mul (dg'' i s (sub hs) y).exp using 1
    dsimp [D,Q]; ring
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hr
    (Eventually.of_forall fun s => (km s).aestronglyMeasurable) fi
    dm.aestronglyMeasurable hD (bi.restrict.const_mul (w i)) deriv).2
  dsimp [D] at d
  rw [integral_const_mul] at d
  exact d

structure Regular (U : ι → Set ℝ) (w : ι → ℝ) (F : ι → ℝ → ℝ) : Prop where
  jet : ∀ r : ℕ, ∀ i, ∀ t ∈ U i,
    HasDerivAt (iteratedDeriv r (F i)) (iteratedDeriv (r+1) (F i) t) t
  bound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ U i, |iteratedDeriv r (F i) t| ≤ C * (w i)^r

theorem regular_integral (B : ι → Set (Vec p)) (ho : ∀ i, IsOpen (U i))
    (wp : ∀ i, 0 < w i) (hf : Controlled U w f) (hg : Controlled U w g) (dg : Decays U g)
    (F : ι → ℝ → ℝ) (repr : ∀ i, ∀ t ∈ U i, F i t = testIntegral B f g i t) :
    Regular U w F := by
  have step {r : ℕ} {P : Kernel ι p} (hP : Controlled U w P)
      (hr : ∀ i, ∀ t ∈ U i, iteratedDeriv r (F i) t = (w i)^r * testIntegral B P g i t) :
      ∃ Q, Controlled U w Q ∧ ∀ i, ∀ t ∈ U i,
        HasDerivAt (iteratedDeriv r (F i)) ((w i)^(r+1) * testIntegral B Q g i t) t := by
    obtain ⟨Q,hQ,dQ⟩ := integral_step B ho wp hP hg dg
    refine ⟨Q,hQ,?_⟩
    intro i t ht
    have e : iteratedDeriv r (F i) =ᶠ[𝓝 t] fun u => (w i)^r * testIntegral B P g i u :=
      Filter.eventually_of_mem ((ho i).mem_nhds ht) (hr i)
    rw [pow_succ, mul_assoc]
    exact ((dQ i t ht).const_mul ((w i)^r)).congr_of_eventuallyEq e
  have induction_eq (r : ℕ) : ∃ P, Controlled U w P ∧ ∀ i, ∀ t ∈ U i,
      iteratedDeriv r (F i) t = (w i)^r * testIntegral B P g i t := by
    induction r with
    | zero => exact ⟨f,hf,fun i t ht => by simpa using repr i t ht⟩
    | succ r ih =>
      obtain ⟨P,hP,hr⟩ := ih
      obtain ⟨Q,hQ,dQ⟩ := step hP hr
      refine ⟨Q,hQ,?_⟩
      intro i t ht
      rw [iteratedDeriv_succ]
      exact (dQ i t ht).deriv
  constructor
  · intro r i t ht
    obtain ⟨P,hP,hr⟩ := induction_eq r
    obtain ⟨Q,hQ,dQ⟩ := step hP hr
    rw [iteratedDeriv_succ,(dQ i t ht).deriv]
    exact dQ i t ht
  · intro r
    obtain ⟨P,hP,hr⟩ := induction_eq r
    obtain ⟨C,cn,b⟩ := uniform_integral B hP hg dg
    refine ⟨C,cn,?_⟩
    intro i t ht
    rw [hr i t ht,abs_mul, abs_of_nonneg (pow_nonneg (wp i).le r),mul_comm]
    exact mul_le_mul_of_nonneg_right (b i t ht) (pow_nonneg (wp i).le r)

theorem within_eq {F : ℝ → ℝ} {S : Set ℝ} (unique : UniqueDiffOn ℝ S)
    (jet : ∀ r : ℕ, ∀ t ∈ S, HasDerivAt (iteratedDeriv r F) (iteratedDeriv (r+1) F t) t)
    (r : ℕ) : ∀ t ∈ S, iteratedDerivWithin r F S t = iteratedDeriv r F t := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro t ht
    rw [iteratedDerivWithin_succ]
    exact ((jet r t ht).hasDerivWithinAt.congr ih (ih t ht)).derivWithin (unique t ht)

theorem smooth_of_jet {F : ℝ → ℝ} {S : Set ℝ} (unique : UniqueDiffOn ℝ S)
    (jet : ∀ r : ℕ, ∀ t ∈ S, HasDerivAt (iteratedDeriv r F) (iteratedDeriv (r+1) F t) t)
    (l : ℕ) : ContDiffOn ℝ (l+1) F S := by
  apply contDiffOn_of_differentiableOn_deriv (n:=(l+1 : ℕ∞))
  intro r _ t ht
  have eq := within_eq unique jet r
  exact ((jet r t ht).hasDerivWithinAt.congr eq (eq t ht)).differentiableWithinAt

end SelfNormalized.FixedEndpoint.Curve
#print axioms SelfNormalized.FixedEndpoint.Curve.regular_integral
