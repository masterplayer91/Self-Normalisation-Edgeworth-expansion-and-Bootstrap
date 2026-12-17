import HD44.WYTailPoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}


variable {A B H C : ℝ} {f : (I → ℝ) → (I → ℝ) → ℂ}
variable {jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}

namespace Inversion

theorem measurable_density (mf : Measurable (Function.uncurry f)) :
    Measurable (density f) :=
  Complex.continuous_re.measurable.comp
    ((mf.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable.div_const _)

theorem frequency_int (mf : Measurable (Function.uncurry f)) (bd : Decay n A f)
    (x : I → ℝ) : Integrable (f x) := by
  have m : Measurable (f x) := mf.comp (measurable_const.prodMk measurable_id')
  exact Integrable.mono' ((Radial.radial_integrable n I).const_mul
    (exp (A*((I.card:ℝ)*Dsize n p)) * exp (-√(I.card:ℝ)*√(Dsize n p)*len I x)))
    m.aestronglyMeasurable (Eventually.of_forall (decay_split bd x))

theorem density_int (mf : Measurable (Function.uncurry f)) (bd : Decay n A f) :
    Integrable (density f) :=
  Integrable.mono' ((Radial.radial_integrable n I).const_mul
    (exp ((A+4)*((I.card:ℝ)*Dsize n p)))) (measurable_density mf).aestronglyMeasurable
    (Eventually.of_forall (density_bound bd))

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
variable {F : ι → (I → ℝ) → (I → ℝ) → ℂ}

theorem density_limit (mf : ∀ᶠ j in l, Measurable (Function.uncurry (F j)))
    (bd : ∀ᶠ j in l, Decay n A (F j))
    (pt : ∀ x v, Tendsto (fun j => F j x v) l (𝓝 (f x v))) (x : I → ℝ) :
    Tendsto (fun j => density (F j) x) l (𝓝 (density f x)) := by
  have hi := (Radial.radial_integrable n I).const_mul
    (exp (A*((I.card:ℝ)*Dsize n p)) * exp (-√(I.card:ℝ)*√(Dsize n p)*len I x))
  have lim : Tendsto (fun j => ∫ v, F j x v) l (𝓝 (∫ v, f x v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun j => F j x) _ ?_ ?_ hi (Eventually.of_forall (pt x))
    · filter_upwards [mf,bd] with j mj bj
      exact (frequency_int mj bj x).aestronglyMeasurable
    · filter_upwards [bd] with j bj
      exact Eventually.of_forall (decay_split bj x)
  exact (Complex.continuous_re.tendsto _).comp (lim.div_const (((2*Real.pi:ℝ):ℂ)^I.card))

theorem space_limit (mf : ∀ᶠ j in l, Measurable (Function.uncurry (F j)))
    (bd : ∀ᶠ j in l, Decay n A (F j))
    (pt : ∀ x v, Tendsto (fun j => F j x v) l (𝓝 (f x v))) (E : Set (I → ℝ)) :
    Tendsto (fun j => ∫ x in E, density (F j) x) l (𝓝 (∫ x in E, density f x)) := by
  have hi := ((Radial.radial_integrable n I).const_mul
    (exp ((A+4)*((I.card:ℝ)*Dsize n p)))).integrableOn (s:=E)
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun j => density (F j)) _ ?_ ?_ hi (Eventually.of_forall (density_limit mf bd pt))
  · filter_upwards [mf] with j mj
    exact (measurable_density mj).aestronglyMeasurable
  · filter_upwards [bd] with j bj
    exact Eventually.of_forall (density_bound bj)

end Inversion

theorem mass_limit_filter {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (n : ℕ) [NeZero n]
    (f : ι → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (g : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (cf : ∀ᶠ j in l, ∀ u, Measurable (Function.uncurry (f j u)))
    (major : ∃ A, ∀ᶠ j in l, ∀ u, Inversion.Decay n A (f j u))
    (pt : ∀ u x v, Tendsto (fun j => f j u x v) l (𝓝 (g u x v))) (z : Vec p) :
    Tendsto (fun j => fullMass I z (f j)) l (𝓝 (fullMass I z g)) := by
  obtain ⟨A,bd⟩ := major
  exact tendsto_finset_sum univ fun u _ =>
    Inversion.space_limit (F:=fun j => f j u) (cf.mono fun _ h => h u)
      (bd.mono fun _ h => h u) (pt u) (Uniform.Cubic.orthant I z)

/-- Sequential dominated convergence for Fourier inversion with a joint
exponential bound. Measurability and domination are needed only eventually. -/
theorem mass_limit (n : ℕ) [NeZero n]
    (f : ℕ → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (g : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (cf : ∀ᶠ j in atTop, ∀ u, Measurable (Function.uncurry (f j u)))
    (major : ∃ A, ∀ᶠ j in atTop, ∀ u, Inversion.Decay n A (f j u))
    (pt : ∀ u x v, Tendsto (fun j => f j u x v) atTop (𝓝 (g u x v))) (z : Vec p) :
    Tendsto (fun j => fullMass I z (f j)) atTop (𝓝 (fullMass I z g)) :=
  mass_limit_filter n f g cf major pt z
end HD44.Six.Counts.SparseRank.Tiles
