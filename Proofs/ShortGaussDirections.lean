import ShortCenterSmooth
/-! Directional derivatives of the short kernel. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix ContDiff

variable {r p : ℕ} {F : E r p → ℝ}

theorem dir_second (sm : ContDiffOn ℝ ∞ F U) (v w z : E r p) (hz : z ∈ U) :
    dir v (dir w F) z = fderiv ℝ (fderiv ℝ F) z v w := by
  let L := ContinuousLinearMap.apply ℝ ℝ w
  have d := (sm.fderiv_of_isOpen isOpen_U (m:=∞) (by simp)).contDiffAt (isOpen_U.mem_nhds hz)
  have e := (L.hasFDerivAt.comp z (d.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact congrArg (fun A : E r p →L[ℝ] ℝ => A v) e

theorem dirs_commute (sm : ContDiffOn ℝ ∞ F U) (v : E r p) (vs : List (E r p))
    (z : E r p) (hz : z ∈ U) : dirs F (v::vs) z = dirs F (vs ++ [v]) z := by
  induction vs generalizing z with
  | nil => rfl
  | cons w vs ih =>
    have sm' := dirs_smooth F sm vs
    have sy := (sm'.contDiffAt (isOpen_U.mem_nhds hz)).isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
    have he : dirs F (v::vs) =ᶠ[𝓝 z] dirs F (vs ++ [v]) :=
      eventually_of_mem (isOpen_U.mem_nhds hz) ih
    rw [dirs,dirs,dir_second sm' v w z hz,sy.eq v w,← dir_second sm' w v z hz]
    exact congrArg (fun A : E r p →L[ℝ] ℝ => A w) he.fderiv_eq

theorem dirs_norm (sm : ContDiffOn ℝ ∞ F U) (vs : List (E r p)) (u : E r p) (hu : u ∈ U)
    (n : ℕ) : ‖iteratedFDeriv ℝ n (dirs F vs) u‖ ≤
      ‖iteratedFDeriv ℝ (n+vs.length) F u‖ * (vs.map (fun v => ‖v‖)).prod := by
  induction vs generalizing n with
  | nil => simp [dirs]
  | cons v vs ih =>
    let L := ContinuousLinearMap.apply ℝ ℝ v
    have d := ((dirs_smooth F sm vs).fderiv_of_isOpen isOpen_U (m:=∞) (by simp)).contDiffAt
      (isOpen_U.mem_nhds hu)
    have l : ‖L‖ ≤ ‖v‖ := by
      apply ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _)
      intro f
      rw [mul_comm]
      exact f.le_opNorm v
    change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ (dirs F vs)) u‖ ≤ _
    rw [L.iteratedFDeriv_comp_left d (WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤))]
    apply (L.norm_compContinuousMultilinearMap_le _).trans
    rw [norm_iteratedFDeriv_fderiv,List.length_cons,List.map_cons,List.prod_cons]
    exact (mul_le_mul l (ih (n+1)) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by rw [show n+1+vs.length=n+(vs.length+1) by omega];ring)

theorem dirs_bound (sm : ContDiffOn ℝ ∞ F U) (vs : List (E r p)) (u : E r p) (hu : u ∈ U) :
    |dirs F vs u| ≤ ‖iteratedFDeriv ℝ vs.length F u‖ * (vs.map (fun v => ‖v‖)).prod := by
  have h := dirs_norm sm vs u hu 0
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.zero_add] at h
  exact h

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.dirs_bound
#print axioms SelfNormalized.FixedEndpoint.Short.dirs_commute
