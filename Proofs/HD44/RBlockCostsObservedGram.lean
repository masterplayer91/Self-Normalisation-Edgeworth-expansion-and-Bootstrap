import HD44.RBlockCostsObservedDef
import HD44.RBlockRescaleGram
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
/-- Compress any factor to p rows without changing its Gram matrix. -/
theorem square_factor (E : Rows m p) : ∃ R : Rows p p, gram E = gram R := by
  have ps : Matrix.PosSemidef (gram E : Counts.Mat p) := by
    constructor
    · ext i j
      simp only [Matrix.conjTranspose_apply,star_trivial,gram,mul_comm (E _ j)]
    intro z
    change 0 ≤ dotProduct z (Matrix.mulVec (gram E) z)
    simp only [dotProduct,Matrix.mulVec,mul_sum]
    rw [square_sample]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have sy : ps.sqrt.transpose=ps.sqrt := ps.posSemidef_sqrt.1
  have sq : ps.sqrt.transpose * ps.sqrt = (gram E : Counts.Mat p) := by
    rw [sy,ps.sqrt_mul_self]
  exact ⟨ps.sqrt,by funext i j; exact (congrFun (congrFun sq i) j).symm⟩

theorem trial_sample (eq : scatter P n x₀ = gram D) (y : Space p) (i j : Fin p) :
    TrialPoly.scatterAt (0 : Rows p p)
      (trialOffset n D + (toTrial n p (toCov p (y-(x₀,0)))).1) i j =
        (p:ℝ)/n * scatter P n y.1 i j := by
  let v := (toTrial n p (toCov p (y-(x₀,0)))).1
  have h : TrialPoly.scatterAt (0 : Rows p p) (trialOffset n D + v) i j =
      TrialPoly.scatterAt (0 : Rows p p) (trialOffset n D) i j +
        17*(v (i,j)+v (j,i)) / mu p p ^ 2 := by
    simp only [TrialPoly.scatterAt,Pi.add_apply]
    ring
  have e (i j : Fin p) : v (i,j) =
      Dsize p p / (34*Dsize n p) * (y.1 (.cov i j) - x₀ (.cov i j)) := rfl
  change TrialPoly.scatterAt _ (trialOffset n D + v) i j = _
  rw [h,trialOffset_eq,TrialPoly.rescaled_gram,←eq,e,e,←mu_sq,←mu_sq]
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have un := mu_pos (n:=n) (p:=p)
  have up := mu_pos (n:=p) (p:=p)
  simp only [scatter,addCenter]
  field_simp
  ring

theorem match_hits {Q : CovArray p} (R : Rows p p)
    (e : ∀ i ∈ I,∀ j ∈ I, gram R i j = Q i j) (r : ℝ) :
    hits (localRows Q I).2 r I = hits R r I := by
  have ex : ∃ f,submatch Q I f := ⟨⟨p,R⟩,e⟩
  have hm : submatch Q I (localRows Q I) := by
    rw [localRows,dif_pos ex]
    exact ex.choose_spec
  have ee : ∀ i ∈ I,∀ j ∈ I,gram (localRows Q I).2 i j = gram R i j :=
    fun i hi j hj => (hm i hi j hj).trans (e i hi j hj).symm
  rw [←minor_hits (localRows Q I).2 I,←minor_hits R I,hits_gram (mask_rows ee)]

/-- The fallback branches agree as well, so the identity extends off
the set of positive definite perturbations. -/
theorem observed_exact (eq : scatter P n x₀ = gram D) (I : Finset (Fin p)) :
    rankMinor P n I = fun y => observedBlock n D I (toCov p (y-(x₀,0))) := by
  funext y
  let Q := scatter P n y.1
  let x := trialOffset n D + (toTrial n p (toCov p (y-(x₀,0)))).1
  let b := √((p:ℝ)/n)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have bp : 0 < b := by unfold b; positivity
  have sc (i j : Fin p) : TrialPoly.scatterAt (0 : Rows p p) x i j = (p:ℝ)/n * Q i j :=
    trial_sample eq y i j
  have u : (toTrial n p (toCov p (y-(x₀,0)))).2 = y.2 := sub_zero _
  unfold rankMinor observedBlock TrialPoly.block
  rw [u]
  change hits (localRows Q I).2 y.2 I = hits (TrialPoly.repr 0 x I) y.2 I
  by_cases he : ∃ f,submatch Q I f
  · obtain ⟨f,hf⟩ := he
    obtain ⟨R,er⟩ := square_factor f.2
    have re : ∀ i ∈ I, ∀ j ∈ I,gram R i j = Q i j := by rw [←er]; exact hf
    have hh : TrialPoly.realizes 0 x I (TrialPoly.rescaled n R) := by
      intro i hi j hj
      rw [TrialPoly.rescaled_gram,re i hi j hj,sc]
    rw [match_hits R re,TrialPoly.repr_hits hh,TrialPoly.rescaled,TrialPoly.hits_scale bp]
  · have ne : ¬∃ R : Rows p p,TrialPoly.realizes 0 x I R := by
      rintro ⟨R,hR⟩
      apply he
      refine ⟨⟨p,b⁻¹ • R⟩,?_⟩
      intro i hi j hj
      change gram (b⁻¹ • R) i j = Q i j
      rw [TrialPoly.gram_scaled,hR i hi j hj,sc,inv_pow,show b^2 = (p:ℝ)/n by
        unfold b;exact sq_sqrt (by positivity),inv_mul_cancel_left₀ (by positivity)]
    rw [localRows,dif_neg he,TrialPoly.repr,dif_neg ne]
    exact congrFun (hits_gram (D:= (0:Rows 1 p)) (R₀:=(0:Rows p p))
      (by funext i j;simp [gram]) y.2) I

end Observed
end Cubic
end Osc
end HD44.Six
