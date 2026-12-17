import HD44.RDensityDesign
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
open Tilt.Jet
open Wild45 (W₁ W₂)
variable [NeZero n] [NeZero p] {ν : ProbabilityMeasure ℝ} {t : ℝ}

def largeBase (η M _K T κ : ℝ) :=
  6*(wordFactor*(Tilt.Jet.Score.price η T κ*fittedBase M T κ))

def largeH (η M K T κ : ℝ) :=
  let D := largeBase η M K T κ
  let f := fun r : ℝ => |r| * (Tilt.Jet.factor η T K D 4 * 2 / 24) + Tilt.Jet.factor η T K D 4 * 2 / 8
  let g := Tilt.Jet.factor η T K D 6 * 2 / 144 / 2
  max 1 (max (max (f (Wild45.raw W₁ 4)) (f (Wild45.raw W₂ 4))) g)

def largeB (η M K T κ : ℝ) :=
  max 1 (4 * amplitude M * (largeH η M K T κ * largeBase η M K T κ))

def largePrice (η M K T κ : ℝ) :=
  2 * max (fittedBase M T κ) (largeB η M K T κ)

theorem largePrice_one (η M K T κ : ℝ) : 1 ≤ largePrice η M K T κ := by
  have h : 1 ≤ largeB η M K T κ := le_max_left _ _
  unfold largePrice
  linarith [le_max_right (fittedBase M T κ) (largeB η M K T κ)]

theorem large_jet_raw (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pt : padded η t) (hv : ν = W₁ ∨ ν = W₂)
    (ne : I.Nonempty) (hi : I.card ≤ order n p) :
    |fitJet Y q t (Wild45.raw ν 4) I| ≤ cover (table F q) (largeB η M K T κ/2) I := by
  let D := Tilt.Jet.Score.price η T κ
  have dn : 1 ≤ D := Tilt.Jet.Score.price_one kp η T
  have fb := one_le_mul_of_one_le_of_one_le dn (fittedBase_one kp (zero_le_one.trans loc.Ap) M)
  obtain ⟨d₄,d₂₂,d₆⟩ := fitted_relative_all mn ep kp ku law loc lo rs design pt (le_refl D)
  have words : WordFit Y q t F (D*fittedBase M T κ) :=
    ⟨fit_relative_words mn ep kp ku law fac loc lo rs design pt dn d₄,
     fit_relative_words mn ep kp ku law fac loc lo rs design pt dn d₂₂,
     fit_relative_words mn ep kp ku law fac loc lo rs design pt dn d₆⟩
  let U := largeBase η M K T κ
  let H := largeH η M K T κ
  let B := largeB η M K T κ
  have un : 0 ≤ U := mul_nonneg (by norm_num) (mul_nonneg
    (show 0 ≤ wordFactor by unfold wordFactor; positivity) (zero_le_one.trans fb))
  have up : 2 ≤ max 2 U := le_max_left _ _
  obtain ⟨w,we,-,-⟩ := invoice_exists ku law fac loc up
  have hw := invoice_incidence un (by linarith only [up]) (le_max_right 2 U) we
  have h1 : 1 ≤ H := le_max_left _ _
  have h4 : |Wild45.raw ν 4| * (Tilt.Jet.factor η T K U 4 * 2 / 24) +
      Tilt.Jet.factor η T K U 4 * 2 / 8 ≤ H := by
    rcases hv with rfl | rfl
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have h6 : Tilt.Jet.factor η T K U 6 * 2 / 144 / 2 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have room : 2 * amplitude M * (H*U) ≤ B/2 := by
    have t : 4 * amplitude M * (H*U) ≤ B := le_max_right _ _
    linarith only [t]
  have bound := fit_faces_bound mn ep kp ku law fac loc lo rs design pt un hw
    (word_fit (zero_le_one.trans fb) words) h1 h4 h6 room
  exact JetBound.major (show 1 ≤ B from le_max_left _ _) bound ne hi

/-- The auxiliary incidence invoice depends only on the analytic constants.
The cap in the jet estimate removes its budget from the bound. -/
theorem large_jet (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pt : padded η t) (hv : ν = W₁ ∨ ν = W₂)
    (ne : I.Nonempty) (hi : I.card ≤ order n p) :
    |fittedApprox ν Y q t t I| ≤ largePrice η M K T κ ^ I.card * joint (table F q) I := by
  let B := largeB η M K T κ
  let D := max (fittedBase M T κ) B
  have bp : 1 ≤ B := le_max_left _ _
  have fn := zero_le_one.trans (fittedBase_one kp (zero_le_one.trans loc.Ap) M)
  have dn : 0 ≤ D := fn.trans (le_max_left _ _)
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed reg.small design mn (by norm_num : (1:ℝ) ≤ 4)
  have bd := (cut_diagonal mn ep kp ku law fac loc lo rs cl pt).2.2 I hi
  have bj := large_jet_raw mn ep kp ku law fac loc lo rs design pt hv ne hi
  have mono {c : ℝ} (cn : 0 ≤ c) (cd : c ≤ D) :
      cover (table F q) c I ≤ cover (table F q) D I :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ cn cd _) (joint_nn (table_nn F q) _)
  unfold fittedApprox addJet
  refine (abs_add_le ..).trans ((add_le_add
    (bd.trans (mono fn (le_max_left _ _)))
    (bj.trans (mono (by linarith only [bp] : 0 ≤ B/2)
      ((by linarith only [bp] : B/2 ≤ B).trans (le_max_right _ _))))).trans ?_)
  rw [←two_mul]
  exact cover_scale dn ne (by norm_num : (1:ℝ) ≤ 2) (le_refl (2*D))

end HD44.Six.Counts.SparseRank.Tiles
