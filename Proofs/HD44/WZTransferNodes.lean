import HD44.WZTransferMeas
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


variable {h k : ℝ}
open GaussianPair

theorem quot4_meas (_mn : 0 ≤ M) (_kp : 0 < κ) (_law : Laws P M κ K b ρ)
    (_rg : Regime n p M κ) (_cl : closeGram P M 4 (trim Y)) (_io : I.card ≤ order n p)
    (_ne : I.Nonempty) (_cen : Tilt.Central n (trim Y) q η T t)
    (i : Fin n) (k : ℕ) (u : I → Bool) :
    Measurable (Function.uncurry (quot4 Y q t I κ i (mesh k) u)) := (quot4_cont ..).measurable

theorem quot33_meas (_mn : 0 ≤ M) (_kp : 0 < κ) (_law : Laws P M κ K b ρ)
    (_rg : Regime n p M κ) (_cl : closeGram P M 4 (trim Y)) (_io : I.card ≤ order n p)
    (_ne : I.Nonempty) (_cen : Tilt.Central n (trim Y) q η T t)
    (i l : Fin n) (k : ℕ) (u : I → Bool) :
    Measurable (Function.uncurry (quot33 Y q t I κ i l (mesh k) u)) := (quot33_cont ..).measurable

theorem quot22_meas (_mn : 0 ≤ M) (_kp : 0 < κ) (_law : Laws P M κ K b ρ)
    (_rg : Regime n p M κ) (_cl : closeGram P M 4 (trim Y)) (_io : I.card ≤ order n p)
    (_ne : I.Nonempty) (_cen : Tilt.Central n (trim Y) q η T t)
    (i : Fin n) (k : ℕ) (u : I → Bool) :
    Measurable (Function.uncurry (quot22 Y q t I κ i (mesh k) u)) := (quot22_cont ..).measurable

namespace StencilMass

theorem mesh_tends : Tendsto mesh atTop (𝓝[≠] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨mesh_zero,Eventually.of_forall fun k => (mesh_pos k).ne'⟩

theorem all4 {P : ℝ → Prop}
    (hp : ∀ s : ℝ, ∀ᶠ h in 𝓝[≠] (0:ℝ), P (s*h)) :
    ∀ᶠ k in atTop, ∀ s ∈ ({2*mesh k,-(2*mesh k),mesh k,-mesh k,0} : Finset ℝ), P s := by
  filter_upwards [mesh_tends.eventually (hp 2),mesh_tends.eventually (hp (-2)),
    mesh_tends.eventually (hp 1),mesh_tends.eventually (hp (-1)),
    mesh_tends.eventually (hp 0)] with k h₂ hn₂ h₁ hn₁ h₀
  simp only [neg_mul,one_mul,zero_mul] at hn₂ h₁ hn₁ h₀
  intro s hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem all33 {P : ℝ → ℝ → Prop}
    (hp : ∀ s w : ℝ, ∀ᶠ h in 𝓝[≠] (0:ℝ), P (s*h) (w*h)) :
    ∀ᶠ k in atTop, ∀ s ∈ ({2*mesh k,-(2*mesh k),mesh k,-mesh k} : Finset ℝ),
      ∀ w ∈ ({2*mesh k,-(2*mesh k),mesh k,-mesh k} : Finset ℝ), P s w := by
  have ht (s : ℝ) : ∀ᶠ k in atTop,
      ∀ w ∈ ({2*mesh k,-(2*mesh k),mesh k,-mesh k} : Finset ℝ), P (s*mesh k) w := by
    filter_upwards [mesh_tends.eventually (hp s 2),mesh_tends.eventually (hp s (-2)),
      mesh_tends.eventually (hp s 1),mesh_tends.eventually (hp s (-1))] with k h₂ hn₂ h₁ hn₁
    simp only [neg_mul,one_mul] at hn₂ h₁ hn₁
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> assumption
  filter_upwards [ht 2, ht (-2), ht 1, ht (-1)] with k h₂ hn₂ h₁ hn₁
  simp only [neg_mul,one_mul] at hn₂ h₁ hn₁
  intro s hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> assumption

theorem all22 {P : ℝ → Prop}
    (hp : ∀ s : ℝ, ∀ᶠ h in 𝓝[≠] (0:ℝ), P (s*h)) :
    ∀ᶠ k in atTop, ∀ s ∈ ({2*mesh k,mesh k,0} : Finset ℝ), P s := by
  filter_upwards [mesh_tends.eventually (hp 2),mesh_tends.eventually (hp 1),
    mesh_tends.eventually (hp 0)] with k h₂ h₁ h₀
  simp only [one_mul,zero_mul] at h₁ h₀
  intro s hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl <;> assumption

end StencilMass
end HD44.Six.Counts.SparseRank.Tiles
