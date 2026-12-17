import HD44.GaussianDifferences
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


def exceed (D : Rows m p) (I : Finset (Fin p)) (u : ℝ) :=
  {z : Vec m | ∀ j ∈ I, u < |linCol D j z|}

def energy (D : Rows m p) (I : Finset (Fin p)) (d : ℝ) (z : Vec m) :=
  d*∑ j ∈ I,(linCol D j z)^2

def Likelihood (D : Rows m p) (I : Finset (Fin p)) (u q s : ℝ)
    (L : Fin k → Fin p → Params p) (g : Params p × ℝ → ℝ) (d l : ℝ) :=
  let E := exceed D I u
  let μ := stdPi (Fin m)
  ∃ R : Vec m → Params p × ℝ → ℝ,
    (∀ᶠ y in 𝓝 ((0:Params p),u), IntegrableOn (fun z => R z y) E μ ∧
      g y = ∫ z in E, R z y ∂μ) ∧
    ∀ vs : List (Option (Fin k × Fin p)), vs ≠ [] → vs.length ≤ k →
      (∀ i ∈ vs, Active I i) → ∀ᶠ h in atTop, ∀ᵐ z ∂μ.restrict E,
        |step (vs.map (unmarked q s L).axis) (R z) (mesh h) (0,u)| ≤
          exp (l*I.card)*exp (energy D I d z / (1+q^2))

theorem relative_of_likelihood {d l : ℝ}
    (h : Central n D q η T α) (dn : 0 ≤ d)
    (bound : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      let E := exceed D I (cut n D q α)
      let μ := stdPi (Fin m)
      exp (-(l*I.card)*(1+q^2)) ≤ μ.real E ∧
      Integrable (fun z => exp (2*energy D I d z)) μ ∧
      (∫ z, exp (2*energy D I d z) ∂μ) ≤ exp (l*I.card) ∧
      Likelihood D I (cut n D q α) q s L (directDiag D I) d l ∧
      Likelihood D I (cut n D q α) q s L (direct D I) d l) :
    Relative n D q α s L (2*exp (l+l)) := by
  intro I ne hi vs vne hl hm
  obtain ⟨base,integral,mg,⟨R,r,g⟩,⟨S,f,w⟩⟩ := bound I ne hi
  have tn := le_add_of_nonneg_right (a:=(1:ℝ)) (sq_nonneg q)
  have xn : ∀ z, 0 ≤ energy D I d z := fun z =>
    mul_nonneg dn (sum_nonneg fun _ _ => sq_nonneg _)
  have a := weighted_derivative _ (directDiag_smooth h hi) r ne.card_pos tn xn base
    integral mg (g vs vne hl hm)
  have b := weighted_derivative _ (direct_smooth h hi) f ne.card_pos tn xn base
    integral mg (w vs vne hl hm)
  have pos : 0 ≤ diagonal n D q α I := measureReal_nonneg
  dsimp only
  rw [abs_of_nonneg pos]
  exact ⟨a,b⟩

end HD44.Six.Counts.SparseRank.Tilt.Jet
