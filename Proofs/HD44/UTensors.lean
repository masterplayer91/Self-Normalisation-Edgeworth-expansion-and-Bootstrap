import HD44.SComplete
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {η M κ K b ρ : ℝ}

/-- The coefficients and number of terms in each observed polynomial are
controlled uniformly before the sample is drawn. Both the derivative bound
and the deterministic weights are supplied by the Gaussian chart. -/
theorem observed_tensors (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) :
    let T := locationCost η K
    ∃ A : ℝ, 1+4*M ≤ A ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
          ∀ j, (face P n (movingFace P n q a j)).Bounded n A := by
  let T := locationCost η K
  let D := Tilt.Jet.Score.price η T κ
  let G := TrialPoly.uniformPrice η T κ * fittedBase M T κ
  let R := relativeWindow η M K T κ D (stepSize η)
  have rp : 0 < R := relativeWindow_pos mn ep kp K T D (stepSize η)
  have sheets := Canon.correction_derivatives (b:=b) (ρ:=ρ) ep mn kp ku
  obtain ⟨Z,⟨U,un,V,hs⟩,gz,zp⟩ :=
    (sheets.and ((eventually_ge_atTop G).and (eventually_ge_atTop (2:ℝ)))).exists
  obtain ⟨δ,τ,tp,hτ⟩ := hs.exists
  let A := max (1+4*M) (massPrice M (2*baseHorizontal η M K T κ U))
  refine ⟨A,le_max_left _ _,min τ R,lt_min tp rp,?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac
  obtain ⟨rt,rr⟩ := lt_min_iff.mp rate
  obtain ⟨ω,we,_,_⟩ := invoice_exists ku law fac loc zp
  obtain ⟨org,line⟩ := hτ n p rt rs P law a ac q loc lo pos F fac ω we
  obtain ⟨ch,_⟩ := chart_reduction (b:=b) (ρ:=ρ) ep mn kp ku
    T U V un n p P law F fac a ac q loc pos rr Z gz (by linarith only [zp]) δ ω we org line
  obtain ⟨_,tiny,room⟩ := window_bills mn ep (step_pos ep) rr
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have rel := chart_derivatives mn ep kp ku law loc pos tiny rs pa le_rfl
  have cost := cost_of_relative mn ep kp ku law loc pos tiny rs ac
    (Tilt.Jet.Score.price_one kp η T) rel
  obtain ⟨D₀,e,h,h'⟩ := origin_chart mn ep kp ku law loc pos tiny rs ac cost room
  have hm := horizontal_mass e h h' ch
  have z : massPrice M (2*baseHorizontal η M K T κ U) ≤ A := le_max_right _ _
  intro j
  have c := jets_bound (hm j 1 le_rfl (by decide)) (hm j 2 (by decide) (by decide))
    (hm j 3 (by decide) le_rfl)
  have v := tensor_mass mn law.mom loc.small (movingFace P n q a j 0) _ c
  exact ⟨v.total.trans z,v.number.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right z
    (zero_le_one.trans size_lb)))⟩

end HD44.Six.Counts.SparseRank
