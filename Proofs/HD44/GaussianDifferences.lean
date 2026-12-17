import HD44.GaussianRatio
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}
variable {W : Weights p C} {H r : ℝ} {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}

open OrdinaryWildThreeHalves.AdaptiveSieve (toll all_tolls)


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {g : V → ℝ} {R : Ω → V → ℝ} {y₀ : V}

theorem step_inside (vs : List V)
    (rep : ∀ᶠ y in 𝓝 y₀, Integrable (fun z => R z y) μ ∧ g y = ∫ z,R z y ∂μ)
    {y : ℕ → V} (hy : Tendsto y atTop (𝓝 y₀)) :
    ∀ᶠ l in atTop, Integrable (fun z => step vs (R z) (mesh l) (y l)) μ ∧
        step vs g (mesh l) (y l) = ∫ z, step vs (R z) (mesh l) (y l) ∂μ := by
  induction vs generalizing y with
  | nil => exact hy.eventually rep
  | cons v vs ih =>
    have yh : Tendsto (fun l => y l + mesh l • v) atTop (𝓝 y₀) := by
      simpa using hy.add (mesh_zero.smul (tendsto_const_nhds (x:=v)))
    filter_upwards [ih hy,ih yh] with l hl hr
    simp only [step]
    exact ⟨(hr.1.sub hl.1).div_const _,by rw [integral_div,integral_sub hr.1 hl.1,hl.2,hr.2]⟩

/-- Differentiation of a Gaussian likelihood on a fixed event only needs
an eventual estimate on each finite difference separately. -/
theorem weighted_derivative [IsProbabilityMeasure μ] {E : Set Ω} {x : Ω → ℝ} {l t : ℝ}
    (vs : List V) (hg : ContDiffAt ℝ ∞ g y₀)
    (rep : ∀ᶠ y in 𝓝 y₀, IntegrableOn (fun z => R z y) E μ ∧ g y = ∫ z in E,R z y ∂μ)
    (kp : 1 ≤ k) (tn : 1 ≤ t)
    (xn : ∀ z,0 ≤ x z) (base : exp (-(l*k)*t) ≤ μ.real E)
    (hi : Integrable (fun z => exp (2*x z)) μ)
    (mg : (∫ z, exp (2*x z) ∂μ) ≤ exp (l*k))
    (bound : ∀ᶠ h in atTop, ∀ᵐ z ∂μ.restrict E,
      |step vs (R z) (mesh h) y₀| ≤ exp (l*k)*exp (x z/t)) :
    |jet vs g y₀| ≤ (2*exp (l+l))^k * μ.real E := by
  have yh := tendsto_const_nhds (x:=y₀) (f:=atTop (α:=ℕ))
  apply le_of_tendsto (Steps.limit hg vs yh).abs
  filter_upwards [step_inside (μ:=μ.restrict E) (R:=R) vs rep yh,bound] with h hs hb
  rw [hs.2]
  exact relative_integral kp tn xn base hi mg hb

end HD44.Six.Counts.SparseRank.Tilt.Jet
