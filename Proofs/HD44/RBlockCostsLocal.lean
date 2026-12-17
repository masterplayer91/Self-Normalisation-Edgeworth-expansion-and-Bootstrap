import HD44.RLevelFaceCharge
import HD44.RBlockDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)}

open scoped ContDiff
open Steps Tilt.Jet
variable {g : Spec p → ℝ} {z : Spec p}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {a u : ℝ} {r : Fin p} {J : Coord p → ℝ} {nn : ∀ i,0 ≤ J i}

/-- The whole extension, including the fallback when the minor has
no representation, is insensitive to coordinates outside the minor. -/
def Restricted (I : Finset (Fin p)) (g : Spec p → ℝ) :=
  ∀ i : Coord p, i ∉ I ×ˢ I → ∀ (x : Spec p) (t : ℝ),
    g (x + t • (basisVec i,(0:ℝ))) = g x

theorem block_restricted (Y : Rows n p) (x₀ : Arr p) (I : Finset (Fin p)) :
    Restricted I (block Y x₀ I) := by
  intro i hi x t
  let x' := x + t • (basisVec i,(0:ℝ))
  have no (j : Fin p) (hj : j ∈ I) (k : Fin p) (hk : k ∈ I) : i ≠ (j,k) := by
    rintro rfl
    exact hi (mem_product.mpr ⟨hj,hk⟩)
  have he : realizes Y (x₀+x'.1) I = realizes Y (x₀+x.1) I := by
    funext E
    unfold realizes
    have hx (j : Fin p) (hj : j ∈ I) (k : Fin p) (hk : k ∈ I) :
        scatterAt Y (x₀+x'.1) j k = scatterAt Y (x₀+x.1) j k := by
      simp [scatterAt,x',basisVec,no j hj k hk,no k hk j hj]
    exact propext (forall_congr' fun j => forall_congr' fun hj =>
      forall_congr' fun k => forall_congr' fun hk => by rw [hx j hj k hk])
  have he' : repr Y (x₀+x'.1) I = repr Y (x₀+x.1) I := by
    unfold repr
    simp only [he]
  change hits (repr Y (x₀+x'.1) I) x'.2 I = hits _ x.2 I
  rw [he',show x'.2 = x.2 by simp [x']]

theorem Restricted.along_axis (h : Restricted I g) (v : Spec p) :
    Restricted I (along v g) := by
  intro i hi x t
  have e : (fun z => g (z + t • (basisVec i,(0:ℝ)))) = g := funext fun z => h i hi z t
  rw [along,←fderiv_comp_add_right,e]
  rfl

theorem Restricted.vanish (h : Restricted I g) (i : Coord p) (hi : i ∉ I ×ˢ I) :
    along (basisVec i,(0:ℝ)) g = fun _ => 0 :=
  Frame.vanish (h i hi)

theorem restricted_sum (X : Coord p → ℝ) (H : ℝ)
    (bound : ∀ i, X i ≤ H) (off : ∀ i, i ∉ I ×ˢ I → X i = 0) :
    ∑ i, X i ≤ (I.card:ℝ)^2 * H := by
  rw [←sum_subset (subset_univ (I ×ˢ I)) (fun i _ hi => off i hi)]
  exact (sum_le_sum fun i _ => bound i).trans_eq (by simp [card_product,sq,mul_assoc])

end HD44.Six.Counts.SparseRank.TrialPoly
