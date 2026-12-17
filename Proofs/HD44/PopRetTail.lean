import HD44.PopRetExceptions
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}


def fullBase (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (B : ℝ) (m : ℕ) := {X : Rows m p | ∀ j r,|after n F V X j r| ≤ B}

def absCharge (n : ℕ) (F : Fin p → Cubic p) (u : ℝ) (j : Fin p) (r : Fin (F j).count)
    (x : Vec p) := u * |(F j).row n r x|

theorem broken_subset (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (E : Set (Vec p)) (B R : ℝ) (un : 0 ≤ u) (n m : ℕ) :
    broken n F V E (B+R) m ⊆ (fullBase n F V B m)ᶜ ∪
      ⋃ j,⋃ r,tail (fun _ : Fin m => absCharge n F u j r) (u*R) := by
  intro X hx
  by_cases z : X ∈ fullBase n F V B m
  · right
    simp only [broken,Set.mem_setOf_eq,not_forall,not_le] at hx
    obtain ⟨j,r,h⟩ := hx
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨r,?_⟩⟩
    change _ ≤ ∑ i,u * |(F j).row n r (X i)|
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ un
    have e : frozenBase n F V E X j r = after n F V X j r -
        (∑ i ∈ kept E X,(F j).row n r (X i)) := by
      unfold frozenBase after changeBy
      rw [←sum_add_sum_compl (kept E X) (fun i => (F j).row n r (X i))]
      ring
    rw [e] at h
    linarith only [h,z j r,abs_sub (after n F V X j r)
        (∑ i ∈ kept E X,(F j).row n r (X i)),
      (abs_sum_le_sum_abs (fun i => (F j).row n r (X i)) (kept E X)).trans
        (sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _))]
  exact Or.inl z

theorem broken_probability (Q : RowLaw p)
    (norm : ∀ j,(F j).Normalized n P A)
    (bd : ∀ j r, BD (absCharge n F u j r))
    (mg : ∀ j r,Z (Q:Measure (Vec p)) (absCharge n F u j r) ≤ exp v)
    (un : 0 ≤ u) (E : Set (Vec p)) (B R : ℝ) (m : ℕ) (V : ∀ j, Fin (F j).count → ℝ) :
    (sample Q m).real (broken n F V E (B+R) m) ≤
      (sample Q m).real (fullBase n F V B m)ᶜ +
      exp ((A+1)*Dsize n p + m*v-u*R) := by
  refine (measureReal_mono (broken_subset F V E B R un n m)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  have s (j : Fin p) (r : Fin (F j).count) :
      (sample Q m).real (tail (fun _ : Fin m => absCharge n F u j r) (u*R)) ≤
        exp (m*v-u*R) := by
    let S : Fin m → RowLaw p := fun _ => Q
    let Y := fun _ : Fin m => absCharge n F u j r
    have q := prod_mgf (Y:=Y) (c:=fun _ => v) S (fun _ => mg j r)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
    exact exponential_tail S (fun _ => bd j r) q (u*R)
  have q (j : Fin p) : (sample Q m).real
      (⋃ r,tail (fun _ : Fin m => absCharge n F u j r) (u*R)) ≤
      exp (A*Dsize n p) * exp (m*v-u*R) := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun r _ => s j r)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (norm j).number (exp_nonneg _)
  refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun j _ => q j)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have pe : (p:ℝ) ≤ exp (Dsize n p) := by
    rw [←Real.log_le_iff_le_exp pp]
    unfold Dsize; linarith [Real.log_natCast_nonneg n]
  refine (mul_le_mul_of_nonneg_right pe (by positivity)).trans_eq ?_
  rw [←exp_add,←exp_add]
  congr 1;ring

end Osc.Retain
end HD44.Six
