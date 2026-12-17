import ShortCenterSelected
import ShortCenterEven
/-! Convert the first directional term into the original-row linear
correction, and record measurability of the compensated test. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}
open RowCoefficient
open scoped ContDiff


theorem split_row (i : Fin r) (x : Vec p) :
    (Pi.single i ((1:ℝ),x) : E r p) = Pi.single i (1,0) + ∑ l, x l • e i l := by
  funext j
  by_cases ji : j = i
  · subst j
    apply Prod.ext
    · simp [Finset.sum_apply,e,Prod.fst_sum]
    · funext k
      simp [Finset.sum_apply,e,Pi.single_apply,Prod.snd_sum]
  · simp [Finset.sum_apply,e,Pi.single_apply,ji]

theorem dir_row (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (i : Fin r) (vs : List (E r p))
    (off : ∀ v ∈ vs, (v i).1 = 0) (z : E r p) (hz : z ∈ U) (zi : (z i).1 = 0)
    (x : Vec p) :
    dir (Pi.single i (1,x)) (dirs (H A B) vs) z =
      ∑ l, x l * dir (e i l) (dirs (H A B) vs) z := by
  have h := first_zero A B sm i vs off z hz zi
  unfold dir at h ⊢
  rw [split_row,map_add,h,zero_add,map_sum]
  exact sum_congr rfl fun l _ => map_smul _ _ _

theorem normalized_measurable (hn : 2*r ≤ n) (np : 0 < n) {F : E r p → ℝ}
    (sm : ContDiffOn ℝ ∞ F U) : Measurable (normalized (J F n) n) :=
  measurable_const.mul (walk_measurable (J_bounded hn np sm) _ _ _ _)

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.dir_row
#print axioms SelfNormalized.FixedEndpoint.Short.normalized_measurable
