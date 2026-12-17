import HD44.ObsPolyLift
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
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open Counts
open Winner (dot freq likelihood translated_mass)
variable {Hmat : Counts.Mat p}

/-- Normalization is by the original sample size even when the Gaussian
representation of an interpolated covariance uses more rows. -/
def atMargin (n : ℕ) (D : Rows m p) (u : ℝ) : Vec p :=
  fun j => u * (columnNorm D j / √(n:ℝ))

def fromRows (n : ℕ) (D : Rows m p) (I : Finset (Fin p)) (i : I) (k : Fin m) :=
  D k i.val / √(n:ℝ)

omit [NeZero p] [NeZero n] in
theorem data_cov (D : Rows m p) (i j : I) :
    ∑ k, fromRows n D I i k * fromRows n D I j k = gram D i j / n := by
  simp only [fromRows,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),←sum_div,gram]

omit [NeZero p] in
theorem hit_project (sy : safe D) (u : ℝ) (z : Vec m) (i : I) :
    u < |linCol D i z| ↔ atMargin n D u i < |project (fromRows n D I) z i| := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have cn : 0 < columnNorm D i := lt_of_le_of_ne (Real.sqrt_nonneg _) (sy i).symm
  have e : project (fromRows n D I) z i = (∑ k, z k * D k i) / √(n:ℝ) := by
    change (∑ k, fromRows n D I i k * z k) = _
    rw [sum_div]
    exact sum_congr rfl fun k _ => by unfold fromRows; ring
  rw [e,linCol,abs_div,abs_of_pos cn,lt_div_iff₀ cn,atMargin,abs_div,
    abs_of_pos (Real.sqrt_pos.mpr np),←mul_div_assoc,div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr np)]

/-- Equality of the fitted intersection probability and its smaller Gaussian
representation. This holds regardless of the rank outside the selected set. -/
theorem hits_eq (sy : safe D) (u : ℝ)
    (matchG : ∀ i ∈ I, ∀ j ∈ I, (Hmat * Hmat.transpose) i j = gram D i j / n) :
    hits D u I = (freq p).real {z | ∀ j ∈ I, atMargin n D u j < |Hmat.mulVec z j|} := by
  let B : I → Fin p → ℝ := fun i k => Hmat i k
  have cv (i j : I) : ∑ k, fromRows n D I i k * fromRows n D I j k = ∑ k, B i k * B j k := by
    rw [data_cov, ←matchG i i.property j j.property, Matrix.mul_apply]; rfl
  let event := {z : EuclideanSpace ℝ I | ∀ i : I, atMargin n D u i < |z i|}
  have dm : MeasurableSet event := by
    rw [show event = ⋂ i : I, {z : EuclideanSpace ℝ I | atMargin n D u i < |z i|} by ext; simp [event]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (((measurable_pi_apply i).comp (EuclideanSpace.equiv I ℝ).continuous.measurable).abs)
  have e := congrArg (fun μ : Measure (EuclideanSpace ℝ I) => μ event)
    (same_block_law (fromRows n D I) B cv)
  dsimp only at e
  rw [Measure.map_apply (project_meas _) dm, Measure.map_apply (project_meas _) dm] at e
  have e1 : project (fromRows n D I) ⁻¹' event = {z | ∀ j ∈ I, u < |linCol D j z|} := by
    ext z
    change (∀ i : I, atMargin n D u i < |project (fromRows n D I) z i|) ↔ _
    simp only [←hit_project sy,Set.mem_setOf_eq,Subtype.forall]
  have e2 : project B ⁻¹' event = {z | ∀ j ∈ I, atMargin n D u j < |Hmat.mulVec z j|} := by
    ext z
    change (∀ i : I, atMargin n D u i < |Hmat.mulVec z i|) ↔ _
    simp only [Subtype.forall,Set.mem_setOf_eq]
  rw [e1,e2] at e
  exact congrArg ENNReal.toReal e

theorem hits_le (sy : safe D) (u : ℝ)
    (matchG : ∀ i ∈ I, ∀ j ∈ I, (Hmat * Hmat.transpose) i j = gram D i j / n) :
    hits D u I ≤ ∑ σ : I → Bool, |normalMass Hmat I σ (atMargin n D u) 0| := by
  rw [hits_eq sy u matchG]
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le
    (fun σ : I → Bool => orth Hmat I σ (atMargin n D u))).trans ?_)
  · intro z hz
    let σ : I → Bool := fun i => decide (0 ≤ Hmat.mulVec z i)
    apply Set.mem_iUnion.mpr
    refine ⟨σ,?_⟩
    intro j hj
    by_cases h : 0 ≤ Hmat.mulVec z j
    · simpa [signVec,hj,σ,h,abs_of_nonneg h] using hz j hj
    · simpa [signVec,hj,σ,h,abs_of_neg (lt_of_not_ge h)] using hz j hj
  · apply sum_le_sum
    intro σ _
    apply le_trans _ (le_abs_self _)
    simp [normalMass,orth]

theorem margin_lower (std : standardRows P) (cl : withinChart P n M (gram D)) (r : Regime n p M κ)
    (loc : Location n p q T) (qu : q ≤ u) (j : Fin p) :
    q - √T / √(Dsize n p) ≤ atMargin n D u j := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let f := columnNorm D j / √(n:ℝ)
  have fn : 0 ≤ f := by unfold f columnNorm; positivity
  have fs : f^2 = gram D j j / n := by
    unfold f columnNorm gram
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt np.le]
    simp [sq]
  have g := (cl j j).trans r.cap
  rw [(std j).2,←fs] at g
  have z : (1 - f)*Dsize n p ≤ 1 := by
    by_cases fl : 1 ≤ f
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr fl) dp.le).trans zero_le_one
    have le : 1 - f ≤ |f^2 - 1| := by
      nlinarith [neg_le_abs (f^2-1),mul_nonneg fn (sub_nonneg.mpr (le_of_not_ge fl))]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left le dp.le).trans (g.trans (by norm_num))
  have ql : q ≤ √T * √(Dsize n p) := by
    rw [←Real.sqrt_mul (zero_le_one.trans loc.Ap)]
    exact (Real.le_sqrt_of_sq_le loc.up)
  have e : q / Dsize n p ≤ √T / √(Dsize n p) := by
    rw [div_le_div_iff₀ dp (Real.sqrt_pos.mpr dp)]
    exact (mul_le_mul_of_nonneg_right ql (Real.sqrt_nonneg _)).trans_eq
      (by rw [mul_assoc,Real.mul_self_sqrt dp.le])
  have e' : q * (1-f) ≤ q / Dsize n p := by
    rw [le_div_iff₀ dp,mul_assoc]; exact mul_le_of_le_one_right loc.sp.le z
  change _ ≤ u * f
  linarith only [e',e,mul_le_mul_of_nonneg_right qu fn]


end Observed
end Cubic
end Osc
end HD44.Six
