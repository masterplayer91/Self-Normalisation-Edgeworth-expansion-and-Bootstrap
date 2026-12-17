import ShortGaussDirections
/-! Evenness of the denominator-loss coordinate survives arbitrary
differentiation in directions tangent to its zero hyperplane. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}
open RowCoefficient
open scoped ContDiff


private theorem along_at_zero {F : E r p → ℝ} (sm : ContDiffOn ℝ ∞ F U)
    (z v : E r p) (hz : z ∈ U) :
    HasDerivAt (fun t : ℝ => F (z + t • v)) (dir v F z) 0 := by
  have dt : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have d := ((sm.contDiffAt (isOpen_U.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have at0 : HasFDerivAt F (fderiv ℝ F z) (z + (0:ℝ) • v) := by simpa using d
  exact at0.comp_hasDerivAt 0 dt

theorem first_even (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) (i : Fin r)
    (z : E r p) (zi : (z i).1 = 0) (t : ℝ) :
    H A B (z + (-t) • (Pi.single i ((1:ℝ), (0 : Vec p)) : E r p)) =
      H A B (z + t • (Pi.single i ((1:ℝ), (0 : Vec p)) : E r p)) := by
  let v := (Pi.single i ((1:ℝ),(0 : Vec p)) : E r p)
  have d : (∑ j, ((z + (-t) • v) j).1^2) = ∑ j, ((z + t • v) j).1^2 := by
    apply sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j; simp [v,zi]
    · simp [v,Pi.single_apply,h]
  have e (j : Fin r) : ((z + (-t) • v) j).2 = ((z + t • v) j).2 := by
    by_cases h : j = i
    · subst j; simp [v]
    · simp [v,Pi.single_apply,h]
  change H A B (z + (-t) • v) = H A B (z + t • v)
  unfold H
  simp only [d,e]

theorem first_zero (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (i : Fin r) (vs : List (E r p))
    (off : ∀ v ∈ vs, (v i).1 = 0) (z : E r p) (hz : z ∈ U) (zi : (z i).1 = 0) :
    dir (Pi.single i (1,0)) (dirs (H A B) vs) z = 0 := by
  let a : E r p := Pi.single i (1,0)
  induction vs generalizing z with
  | nil =>
    let f := fun t : ℝ => H A B (z + t • a)
    have d : HasDerivAt f (dir a (H A B) z) 0 := along_at_zero sm z a hz
    have d' : HasDerivAt (fun t : ℝ => f (-t)) (dir a (H A B) z * (-1)) 0 := by
      have b : HasDerivAt f (dir a (H A B) z) (-(0:ℝ)) := by simpa using d
      exact b.comp 0 (hasDerivAt_id' (0:ℝ)).neg
    have e : (fun t : ℝ => f (-t)) = f := funext fun t => first_even A B i z zi t
    rw [e] at d'
    change dir a (H A B) z = 0
    linarith [d.unique d']
  | cons v vs ih =>
    have vi := off v (List.mem_cons_self ..)
    have off' := fun w (hw : w ∈ vs) => off w (List.mem_cons_of_mem v hw)
    have d := along_at_zero (dirs_smooth _ sm (a::vs)) z v hz
    have ev : (fun t : ℝ => dirs (H A B) (a::vs) (z+t • v)) =ᶠ[𝓝 0] (fun _ => 0) := by
      have c : Continuous (fun t : ℝ => z + t • v) := by fun_prop
      have b := c.continuousAt.preimage_mem_nhds (isOpen_U.mem_nhds
        (show z + (0:ℝ) • v ∈ U by simpa using hz))
      filter_upwards [b] with t ht
      exact ih off' _ ht (by simp [vi,zi])
    have vz : dir v (dirs (H A B) (a::vs)) z = 0 := by
      rw [← d.deriv,ev.deriv_eq]
      simp
    have sm' := dirs_smooth _ sm vs
    have sy := (sm'.contDiffAt (isOpen_U.mem_nhds hz)).isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
    change dir a (dir v (dirs (H A B) vs)) z = 0
    rw [dir_second sm' a v z hz,sy.eq a v,← dir_second sm' v a z hz]
    exact vz

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.first_zero
