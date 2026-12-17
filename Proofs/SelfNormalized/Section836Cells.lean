import SelfNormalized.Section836Pattern
import SelfNormalized.Section836Budget
import SelfNormalized.Section836Partial
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {ν : ProbabilityMeasure ℝ} {x y : Rows n p}
variable {P : (Fin n → ℝ) → ℝ} {z d : Fin p → ℝ}
variable {v e b a q c : ℝ} {F : Matrix (Fin p) (Fin p) ℝ}
variable {u : ℕ → ℝ} {f w : Finset (Fin p) → ℝ}

theorem tangent_cells (pm : Measurable P)
    (mp : 1 ≤ m) (wn : ∀ J, 0 ≤ w J) (an : 0 ≤ a)
    (um : Monotone u) (un : ∀ k, 0 ≤ u k) (one : 1 ≤ u 1) (dn : ∀ j, 0 ≤ d j)
    (major : ∀ J ⊆ ordinarySet u d, |f J| ≤ cover w a J)
    (all : ∀ J,J.card ≤ m → |f J| ≤ (1+∑ j ∈ J,d j)*cover w a J)
    (test : ∀ J ⊆ ordinarySet u d,J.card ≤ m → admissible u d J →
      |(Base.sample ν n).real (tangentSet y P t z J)-f J| ≤ (∑ j ∈ J,d j)*cover w a J)
    (budget : (1/2:ℝ)^m * generating w (2*a) +
        10*(∑ j, coeff u (cover w a) j*d j) + |partialSum f univ m-v| ≤ e) :
    Nonempty (Cells (Base.sample ν n) (pattern y P t (ordinarySet u d) z) v e) := by
  let S := ordinarySet u d
  have gn := cover_nn wn an
  have r := restore_schedule un dn gn um one
    (S:=S) (fun _ h => ordinary_lost h) all
  refine ⟨⟨S,m,mp,w,wn,a,an,u,um,un,d,dn,fun _ h => ordinary_keep h,
    f,tangent_meas y t S z pm,major,?_,fun _ => 0,?_,?_⟩⟩
  · intro J sub len ok
    rw [tangent_exact sub]
    refine (test _ sub len ok).trans (mul_le_mul_of_nonneg_right ?_ (gn _))
    exact le_mul_of_one_le_left (sum_nonneg (fun _ _ => dn _))
      (one.trans (um (show 1 ≤ J.card+1 by omega)))
  · intro j hj
    rw [tangent_absent _ hj, measureReal_empty]
  · simp only [sum_const_zero,zero_add]
    have h := abs_sub_le (partialSum f S m) (partialSum f univ m) v
    linarith only [budget,h,r]

theorem signed_center {g : Finset (Fin p) → ℝ} (mp : 1 ≤ m)
    (z₀ : |gaussianMaxCDF F t + partialSum g univ m - v| ≤ q) :
    |partialSum (fun J => upperIntersection F J t + g J) univ m-v| ≤
      (1/2:ℝ)^m * generating (gaussianAtoms F t) 2 + q := by
  have a := gaussian_layer (S:=univ) (atoms_pos F t) mp
  rw [gaussian_avoid] at a
  rw [partial_add]
  have id : (fun J => upperIntersection F J t) = joint (gaussianAtoms F t) :=
    funext fun J => (atoms_are_intersections F t J).symm
  rw [id]
  refine (abs_sub_le _ (gaussianMaxCDF F t+partialSum g univ m) v).trans ?_
  rw [add_sub_add_right_eq_sub]
  exact add_le_add a z₀

#print axioms tangent_cells
#print axioms signed_center
end OrdinaryWildThreeHalves.Calibration.Endpoints
