import HD44.RBlockCostsObservedDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows p p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

open TrialPoly (Arr Coord Spec basisVec covar marking marking_nn stretched)
variable {a₀ : ℝ} {f g : Spec p → ℝ} {z₀ : Spec p} {J : Slot p → ℝ} {jn : ∀ i, 0 ≤ J i}
theorem along_linear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] Spec p) (x v : V) (sm : ContDiffAt ℝ ∞ f (L x)) :
    along v (f ∘ L) =ᶠ[𝓝 x] (along (L v) f) ∘ L := by
  filter_upwards [L.continuous.continuousAt.eventually (diff_near sm)] with z hz
  rw [along,(hz.hasFDerivAt.comp z L.hasFDerivAt).fderiv]
  rfl

theorem trial_origin (n p : ℕ) [NeZero n] [NeZero p] (r : ℝ) :
    toTrial n p (0,r) = (0,r) := by
  change ((Dsize p p / (34*Dsize n p)) • (0:Arr p), r) = _
  rw [smul_zero]

theorem trial_axis (n p : ℕ) [NeZero n] [NeZero p] (q : ℝ) (i : Option (Coord p)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      toTrial n p (stretched n p q i) = c • stretched p p q i := by
  cases i with
  | none => exact ⟨1,zero_le_one,le_rfl,by rw [one_smul]; exact trial_origin _ _ _⟩
  | some i =>
    refine ⟨1/34,by norm_num,by norm_num,?_⟩
    change ((Dsize p p / (34*Dsize n p)) • ((Dsize n p/q^2) • basisVec i),(0:ℝ)) = _
    have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
    simp only [stretched,Prod.smul_mk,smul_zero,smul_smul]
    rw [show Dsize p p / (34*Dsize n p) * (Dsize n p/q^2) = 1/34 * (Dsize p p/q^2) by
      by_cases hq : q = 0
      · simp [hq]
      field_simp
      ring]

theorem trial_words (n : ℕ) [NeZero n] (sm : ContDiffAt ℝ ∞ f (0,r))
    (w : TrialPoly.StretchedWords p q f (0,r) k H) :
    TrialPoly.StretchedWords n q (f ∘ toTrial n p) (0,r) k H := by
  induction k generalizing f H with
  | zero =>
    intro vs hv
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
    subst vs
    simpa only [List.map_nil,jet,Function.comp_apply,trial_origin] using w.val
  | succ k ih =>
    rintro (_|⟨i,vs⟩) hv
    · simpa only [List.map_nil,jet,Function.comp_apply,trial_origin] using w.val
    have le := Nat.le_of_succ_le_succ hv
    obtain ⟨c,cn,cu,e⟩ := trial_axis n p q i
    have a := along_linear (toTrial n p) (0,r) (stretched n p q i)
      (show ContDiffAt ℝ ∞ f (toTrial n p (0,r)) by rwa [trial_origin])
    rw [List.map_cons,jet,jet_near a,e]
    exact (ih (smooth_along sm _) (w.edge sm i cn) vs le).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans w.val) cu)

theorem observed_restricted (n : ℕ) [NeZero n] (D : Rows p p) (I : Finset (Fin p)) :
    TrialPoly.Restricted I (observedBlock n D I) := by
  intro i hi x r
  have e : toTrial n p (r • (basisVec i,(0:ℝ))) =
      (Dsize p p / (34*Dsize n p) * r) • (basisVec i,(0:ℝ)) := by
    change ((Dsize p p / (34*Dsize n p)) • (r • basisVec i),r • (0:ℝ)) = _
    simp only [Prod.smul_mk,smul_zero,smul_smul]
  rw [observedBlock,observedBlock,map_add,e]
  exact TrialPoly.block_restricted _ _ _ i hi _ _

end Observed
end Cubic
end Osc
end HD44.Six
