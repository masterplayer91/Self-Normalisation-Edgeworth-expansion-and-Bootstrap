import HD44.XCUniform
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


def covDelta (P : RowLaw p) (n : ℕ) [NeZero n] (s : Slot p) :=
  if isCov s then Osc.Cubic.Observed.delta P n s else 0

def path {ι : Type} (H : ι → ℝ) (t : ℝ) := -H + t • H
@[simp] theorem path_zero {ι : Type} (H : ι → ℝ) : path H 0 = -H := by simp [path]
@[simp] theorem path_one {ι : Type} (H : ι → ℝ) : path H 1 = 0 := by simp [path]

def Shift (P : RowLaw p) (n : ℕ) [NeZero n] (H : Slot p → ℝ) :=
  (∀ i j, H (.cov i j) = Osc.Cubic.Observed.delta P n (.cov i j)) ∧
  ∀ s, H s = Osc.Cubic.Observed.delta P n s ∨ H s = 0

theorem shift_full (P : RowLaw p) (n : ℕ) [NeZero n] : Shift P n (Osc.Cubic.Observed.delta P n) :=
  ⟨fun _ _ => rfl,fun _ => Or.inl rfl⟩
theorem shift_cov (P : RowLaw p) (n : ℕ) [NeZero n] : Shift P n (covDelta P n) := by
  simp [Shift, covDelta, isCov]
  intro s
  split <;> simp

theorem shift_slot (sh : Shift P n x) (ht : t ∈ unitSeg) (s : Slot p) :
    |addCenter P n (path x t) s| ≤ |Osc.Cubic.Observed.delta P n s| := by
  simp only [addCenter,path,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  rcases sh.2 s with h|h
  · rw [h,←add_assoc,add_neg_cancel,zero_add,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  simp [h]

theorem shift_scatter (sh : Shift P n x) (t : ℝ) (i j : Fin p) :
    Osc.Cubic.Observed.scatter P n (path x t) i j = t * Osc.Cubic.Observed.scatter P n 0 i j + (1-t) * (n * correl P i j) := by
  simp only [Osc.Cubic.Observed.scatter,addCenter,Pi.zero_apply,path,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,
    smul_eq_mul,sh.1]
  ring

theorem shift_close (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p < 1) (sh : Shift P n x) (ht : t ∈ unitSeg) :
    withinChart P n M (Osc.Cubic.Observed.scatter P n (path x t)) := by
  intro i j
  have h := close_zero mn mom rs i j
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [shift_scatter sh,show (t * Osc.Cubic.Observed.scatter P n 0 i j + (1-t) * (n * correl P i j))/n -
    correl P i j = t * (Osc.Cubic.Observed.scatter P n 0 i j / n - correl P i j) by field_simp;ring,
    abs_mul,abs_of_nonneg ht.1,mul_left_comm]
  exact (mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans size_lb)
    (abs_nonneg _)) ht.2).trans h

theorem shift_factor (fac : Factor P F) (sh : Shift P n x) (ht : t ∈ unitSeg) :
    ∃ D : Rows p p, Osc.Cubic.Observed.scatter P n (path x t) = gram D := by
  have ps : Matrix.PosSemidef (Osc.Cubic.Observed.scatter P n (path x t) : Mat p) := by
    constructor
    · ext i j
      simp only [Matrix.conjTranspose_apply,star_trivial,Osc.Cubic.Observed.scatter,corr_symm P j i]
      ring
    intro z
    change 0 ≤ dotProduct z (Matrix.mulVec (Osc.Cubic.Observed.scatter P n (path x t)) z)
    have k : 0 ≤ ∑ i, ∑ j,z i*(Osc.Cubic.Observed.scatter P n 0 i j*z j) := by
      rw [square_identity]
      exact mul_nonneg (Nat.cast_nonneg n) (integral_nonneg (fun _ => sq_nonneg _))
    have l : 0 ≤ ∑ i, ∑ j,z i*(gram (rowsOf F) i j*z j) := by
      rw [square_sample]
      exact sum_nonneg fun _ _ => sq_nonneg _
    apply (add_nonneg (mul_nonneg ht.1 k)
      (mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg (Nat.cast_nonneg n) l))).trans_eq
    simp only [dotProduct,Matrix.mulVec,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [shift_scatter sh,show gram (rowsOf F) i j = correl P i j from fac i j]
    ring
  have sy : ps.sqrt.transpose=ps.sqrt := ps.posSemidef_sqrt.1
  have sq : ps.sqrt.transpose * ps.sqrt = Osc.Cubic.Observed.scatter P n (path x t) := by
    rw [sy,ps.sqrt_mul_self]
  exact ⟨ps.sqrt,by funext i j; exact (congrFun (congrFun sq i) j).symm⟩

end HD44.Six.Counts.SparseRank.Pop
