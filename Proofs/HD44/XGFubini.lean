import HD44.XGDecay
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

open Tiles.Inversion (density Decay decay_split density_bound)
open Tiles (fullMass)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → (I → ℝ) → (I → ℝ) → ℂ} {A : ℝ}

theorem density_exchange (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mf : Measurable (fun z : Ω × ((I → ℝ) × (I → ℝ)) => f z.1 z.2.1 z.2.2))
    (bd : ∀ w, Decay n A (f w)) (x : I → ℝ) :
    density (fun x v => ∫ w, f w x v ∂μ) x = ∫ w, density (f w) x ∂μ := by
  have m : Measurable (fun z : Ω × (I → ℝ) => f z.1 x z.2) :=
    mf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have b := (Tiles.Radial.radial_integrable n I).const_mul
    (exp (A*((I.card:ℝ)*Dsize n p)) * exp (-√(I.card:ℝ)*√(Dsize n p)*len I x))
  have h : Integrable (Function.uncurry (fun w v => f w x v)) (μ.prod volume) := by
    refine ((integrable_const (μ:=μ) (1:ℝ)).mul_prod b).mono' m.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by rw [one_mul];exact decay_split (bd z.1) x z.2
  have hi : Integrable (fun w => ∫ v, f w x v) μ := h.integral_prod_left
  unfold density
  rw [←integral_integral_swap h]
  simp only [←Complex.ofReal_pow,Complex.div_ofReal_re]
  rw [integral_div]
  exact congrArg (fun t => t / ((2*Real.pi:ℝ)^I.card)) (integral_re hi).symm

theorem density_joint (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mf : Measurable (fun z : Ω × ((I → ℝ) × (I → ℝ)) => f z.1 z.2.1 z.2.2))
    (bd : ∀ w, Decay n A (f w)) (E : Set (I → ℝ)) :
    Integrable (Function.uncurry (fun w x => density (f w) x)) (μ.prod (volume.restrict E)) := by
  have m : Measurable (fun z : (Ω × (I → ℝ)) × (I → ℝ) => f z.1.1 z.1.2 z.2) :=
    mf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have md : Measurable (fun z : Ω × (I → ℝ) => density (f z.1) z.2) :=
    Complex.continuous_re.measurable.comp
      ((m.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable.div_const _)
  have b := (Tiles.Radial.radial_integrable n I).const_mul (exp ((A+4)*((I.card:ℝ)*Dsize n p)))
  refine ((integrable_const (μ:=μ) (1:ℝ)).mul_prod (b.integrableOn (s:=E))).mono'
    md.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by rw [one_mul,Real.norm_eq_abs];exact density_bound (bd z.1) z.2

theorem mass_exchange (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}
    (mg : ∀ u, Measurable (fun z : Ω × ((I → ℝ) × (I → ℝ)) => g z.1 u z.2.1 z.2.2))
    (bd : ∀ w u, Decay n A (g w u)) (a : Vec p) :
    fullMass I a (fun u x v => ∫ w, g w u x v ∂μ) =
      ∫ w, fullMass I a (g w) ∂μ := by
  let E := Uniform.Cubic.orthant I a
  have hj (u : I → Bool) := density_joint (f:=fun w => g w u) μ (mg u) (fun w => bd w u) E
  change (∑ u, ∫ x in E, density (fun x v => ∫ w, g w u x v ∂μ) x) =
    ∫ w, ∑ u, (∫ x in E, density (g w u) x) ∂μ
  have hi (u : I → Bool) : Integrable (fun w => ∫ x in E, density (g w u) x) μ := (hj u).integral_prod_left
  rw [integral_finset_sum univ (fun u _ => hi u)]
  apply sum_congr rfl
  intro u _
  simp_rw [density_exchange (f:=fun w => g w u) μ (mg u) (fun w => bd w u)]
  exact (integral_integral_swap (hj u)).symm

end HD44.Six.Counts.SparseRank.Pop
