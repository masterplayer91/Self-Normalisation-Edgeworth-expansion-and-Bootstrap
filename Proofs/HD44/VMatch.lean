import HD44.VSplit
import HD44.VUniform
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

open Uniform.Cubic
open Osc.Retain (density lowPart Reduced signedDensity observed_match)
variable {n p k : ℕ} [NeZero n] [NeZero p]
variable {P : RowLaw p} {F : Mat p} {I : Finset (Fin p)}
variable {Y : Faces n p} {D : Set (Rows n p)} {a t : Vec p}
variable {q B L G J c σ z T : ℝ}

/-- Only the low-frequency integral, the signed reference and spatial tails
appear in the remaining local comparison. -/
def ObservedLowMatch (P : RowLaw p) (Y : Faces n p) (a : Vec p) (D : Set (Rows n p))
    (I : Finset (Fin p)) (σ : ℝ) (t : Vec p) (z B L G c : ℝ) :=
  ∃ U : Set (I → ℝ), MeasurableSet U ∧ ∃ g h : (I → Bool) → (I → ℝ) → ℝ,
    (∀ u, IntegrableOn (g u) (Uniform.Cubic.orthant I t)) ∧
    (∀ u, IntegrableOn (h u) (Uniform.Cubic.orthant I t ∩ U)) ∧
    (∀ u, ∀ x ∈ Uniform.Cubic.orthant I t ∩ U, ∃ θ : Vec p, On θ I ∧
      ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) ∧ 0 ≤ ∑ j,θ j*extendI I x j ∧
      exp (-G*((I.card:ℝ)*Dsize n p)) +
        ‖lowPart P Y a D (selectSigns I u) θ (extendI I x) I σ c - (g u x : ℂ)‖ ≤ h u x) ∧
    |Tiles.mass I t g - z| + (∑ u,Tiles.charge (Uniform.Cubic.orthant I t) U
      (signedDensity P Y a D I σ u) (g u) (h u)) ≤ B

theorem observed_match_of_low
    (loc : ObservedLowMatch P Y a D I σ t z B L G c)
    (err : ∀ (s θ x : Vec p), (∀ j, |s j| = 1) → On θ I →
      ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → 0 ≤ ∑ j,θ j*x j →
      ‖(density P Y a D s x I σ : ℂ) - lowPart P Y a D s θ x I σ c‖ ≤
        exp (-G*((I.card:ℝ)*Dsize n p))) :
    ∃ U : Set (I → ℝ), Tiles.Match I t U (signedDensity P Y a D I σ) z B := by
  obtain ⟨U,me,g,h,gi,hi,pt,bd⟩ := loc
  refine ⟨U,me,g,h,gi,hi,?_,bd⟩
  intro u x hx
  obtain ⟨θ,hθ,ht,tx,he⟩ := pt u x hx
  have high := err _ θ (extendI I x) (select_abs I u) hθ ht tx
  rw [signedDensity,←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add high le_rfl).trans he)

def ObservedComparisonsLow (P : RowLaw p) (Y : Faces n p) (a : Vec p) (D : Set (Rows n p))
    (F : Mat p) (q B T κ J c L G : ℝ) (φ : Sheet p) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    let b := blockExponent n p I.card T κ
    let w := blurWidth n p I.card q
    let σ := scaleB n p I.card J q
    let allowance := B^(2*I.card) * goalRate n p * joint (table F q) I + exp (-b)/2
    ∀ r : ℝ, r = 2*w ∨ r = -(2*w) →
      ObservedLowMatch P Y a D I σ (fun j => a j+r) (φ I) allowance L G c

def PositiveFaces (Y : Faces n p) (D : Set (Rows n p)) (q : ℝ) :=
  ∀ k, k ≤ order n p → ∀ X ∈ D, ∀ j, 2*blurWidth n p k q ≤ Y j X

theorem observed_kernel_of_low {φ : Sheet p}
    (red : Reduced P n Y a D q T κ J c L G)
    (pos : PositiveFaces Y D q)
    (low : ObservedComparisonsLow P Y a D F q B T κ J c L G φ) :
    KernelEstimate (sample P n) (popLinear n p) Y n F q B T κ
      (goalRate n p) (fun _ => 0) φ := by
  obtain ⟨me,my,red⟩ := red
  intro I ne io
  obtain ⟨sp,_,hp,w,tail,rare,_,bound⟩ := red I ne io
  have wn : 0 ≤ blurWidth n p I.card q := w ▸ (mul_pos sp hp).le
  refine ⟨D,scaleB n p I.card J q,heightB n p I.card J,me,sp,hp,w,tail,rare,?_,?_⟩
  · obtain ⟨U,m⟩ := observed_match_of_low (low I ne io _ (Or.inl rfl)) bound
    have b := observed_match my me sp m (fun X hx j _ => by linarith only [pos _ io X hx j,wn])
    simp only [sum_const_zero,add_zero]
    exact sub_le_comm.mp ((le_abs_self _).trans ((abs_sub_comm ..).trans_le b))
  · obtain ⟨U,m⟩ := observed_match_of_low (low I ne io _ (Or.inr rfl)) bound
    have b := observed_match my me sp m (fun X hx j _ => by linarith only [pos _ io X hx j])
    simp only [sum_const_zero,add_zero]
    exact sub_le_iff_le_add'.mp (abs_le.mp b).2

end HD44.Six.Counts.SparseRank
