import HD44.XGFubini
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Tiles (fullMass GoodMass)
open Tiles.Inversion (Decay)
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Z : Ω → E} {R : ℝ}
  {f : E → (I → Bool) → (I → ℝ) × (I → ℝ) → ℂ}

theorem parameter_decay (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (ne : I.Nonempty) (R : ℝ)
    (cf : ∀ u, Continuous (fun z : E × ((I → ℝ) × (I → ℝ)) => f z.1 u z.2))
    (ff : ∀ a u, RadialSix (f a u)) :
    ∃ A, ∀ a, ‖a‖ ≤ R → ∀ u,
      Decay n A (fun x v => gaussianWave P I κ u x v * f a u (x,v)) := by
  have co := (isCompact_closedBall (0:E) R).prod
    ((Tiles.Inner.compact_ball n I 1).prod (Tiles.Inner.compact_ball n I 1))
  have hc : Continuous (fun z : E × ((I → ℝ) × (I → ℝ)) => fun u => f z.1 u z.2) :=
    continuous_pi cf
  obtain ⟨C,bd⟩ := co.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨decayCost (6^7*exp |C|) K κ,?_⟩
  intro a ha u x v
  refine wave_decay n kp law ne (by positivity) u x v
    (polynomial_bound (ff a u) (G:=C) ne (n:=n) ?_ x v)
  intro x v hx hv
  have h := bd (a,(x,v)) ⟨by simpa [Metric.mem_closedBall] using ha,hx,hv⟩
  refine ((norm_le_pi_norm (fun u => f a u (x,v)) u).trans h).trans ?_
  have hC : 0 ≤ C := (norm_nonneg _).trans h
  have hn : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  exact (le_mul_of_one_le_right hC hn).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem fixed_good (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (ne : I.Nonempty)
    {g : (I → Bool) → (I → ℝ) × (I → ℝ) → ℂ}
    (cg : ∀ u, Continuous (g u)) (fg : ∀ u, RadialSix (g u)) :
    GoodMass n (fun u x v => gaussianWave P I κ u x v * g u (x,v)) := by
  obtain ⟨A,h⟩ := parameter_decay (f:=fun _ : ℝ => g) n kp law ne 0
    (fun u => (cg u).comp continuous_snd) (fun _ => fg)
  exact ⟨fun u => ((gaussianWave_cont P I κ u).mul (cg u)).measurable,
    A,h (0:ℝ) (by simp)⟩

theorem average_mass (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (ne : I.Nonempty) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mz : Measurable Z) (bz : ∀ w, ‖Z w‖ ≤ R)
    (cf : ∀ u, Continuous (fun z : E × ((I → ℝ) × (I → ℝ)) => f z.1 u z.2))
    (ff : ∀ a u, RadialSix (f a u)) (z : Vec p) :
    let wave := fun u x v => gaussianWave P I κ u x v * (∫ w, f (Z w) u (x,v) ∂μ)
    GoodMass n wave ∧ fullMass I z wave =
      ∫ w, fullMass I z (fun u x v => gaussianWave P I κ u x v * f (Z w) u (x,v)) ∂μ := by
  obtain ⟨A,b⟩ := parameter_decay n kp law ne R cf ff
  intro wave
  constructor
  · refine ⟨fun u => ((gaussianWave_cont P I κ u).mul (param_cont μ mz bz (cf u))).measurable,A,?_⟩
    intro u x v
    unfold wave
    rw [←integral_const_mul]
    simpa [Measure.real] using
      (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ (fun w => b (Z w) (bz w) u x v)))
  unfold wave
  simp_rw [←integral_const_mul]
  refine mass_exchange μ (g:=fun w u x v => gaussianWave P I κ u x v * f (Z w) u (x,v))
    ?_ (fun w => b (Z w) (bz w)) z
  intro u
  exact ((gaussianWave_cont P I κ u).measurable.comp measurable_snd).mul
    ((cf u).measurable.comp ((mz.comp measurable_fst).prodMk measurable_snd))

end HD44.Six.Counts.SparseRank.Pop
