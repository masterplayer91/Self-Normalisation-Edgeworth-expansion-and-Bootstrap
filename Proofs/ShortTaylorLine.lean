import ShortTaylor
import ShortGaussDirections
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix ContDiff
open Set (Icc)
variable {p s r n : ℕ} {K : ℝ}

variable {F : E r p → ℝ}

theorem line_smooth (sm : ContDiffOn ℝ ∞ F U) (c : ℝ) (vs : List (E r p)) (y : E r p)
    {t : ℝ} (ht : t • y ∈ U) : ContDiffAt ℝ ∞ (fun u : ℝ => c * dirs F vs (u • y)) t :=
  contDiffAt_const.mul (((dirs_smooth F sm vs).contDiffAt (isOpen_U.mem_nhds ht)).comp t
    (contDiffAt_id.smul contDiffAt_const))

theorem line_deriv (sm : ContDiffOn ℝ ∞ F U) (c : ℝ) (vs : List (E r p)) (y : E r p)
    {t : ℝ} (ht : t • y ∈ U) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ => c * dirs F vs (u • y)) t =
      c * dirs F (List.replicate k y ++ vs) (t • y) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    let L := List.replicate k y ++ vs
    have e : iteratedDeriv k (fun u : ℝ => c * dirs F vs (u • y)) =ᶠ[𝓝 t]
        fun u : ℝ => c * dirs F L (u • y) := by
      have a : Continuous (fun u : ℝ => u • y) := by fun_prop
      filter_upwards [a.continuousAt.preimage_mem_nhds (isOpen_U.mem_nhds ht)] with u hu
      exact ih hu
    have d : HasDerivAt (fun u : ℝ => u • y) y t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const y
    have g := ((dirs_smooth F sm L).contDiffAt (isOpen_U.mem_nhds ht)).differentiableAt
      (by simp)
    rw [iteratedDeriv_succ,e.deriv_eq,List.replicate_succ,List.cons_append]
    exact ((g.hasFDerivAt.comp_hasDerivAt t d).const_mul c).deriv

theorem dirs_apply_map {α : Type*} (sm : ContDiffOn ℝ ∞ F U) (vs : List α) (g : α → E r p)
    (z : E r p) (hz : z ∈ U) :
    dirs F (vs.map g) z = iteratedFDeriv ℝ vs.length F z (fun i => g (vs.get i)) := by
  induction vs generalizing z with
  | nil =>
    change F z = iteratedFDeriv ℝ 0 F z _
    rw [iteratedFDeriv_zero_apply]
  | cons v vs ih =>
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin vs.length => E r p) ℝ
      (fun i => g (vs.get i))
    have e : dirs F (vs.map g) =ᶠ[𝓝 z] L ∘ iteratedFDeriv ℝ vs.length F :=
      eventually_of_mem (isOpen_U.mem_nhds hz) (fun u hu => ih u hu)
    have fd := (sm.contDiffAt (isOpen_U.mem_nhds hz)).iteratedFDeriv_right
      (m:=1) (i:=vs.length) (by
        rw [← Nat.cast_one (R:=WithTop ℕ∞),← Nat.cast_add]
        exact nat_le_inf _)
    have h := (L.hasFDerivAt.comp z (fd.differentiableAt le_rfl).hasFDerivAt).fderiv
    rw [List.map_cons,dirs,dir,e.fderiv_eq,h]
    simp only [List.length_cons]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

theorem dirs_apply (sm : ContDiffOn ℝ ∞ F U) (vs : List (E r p)) (z : E r p) (hz : z ∈ U) :
    dirs F vs z = iteratedFDeriv ℝ vs.length F z vs.get := by
  simpa using dirs_apply_map sm vs id z hz

theorem cont_dirs_nil {α : Type*} [TopologicalSpace α] (vs : List (α → E r p))
    (hc : ∀ v ∈ vs, Continuous v) (sm : ContDiffOn ℝ ∞ F U) :
    Continuous (fun a => dirs F (vs.map fun v => v a) 0) := by
  have hz : (0 : E r p) ∈ U := by norm_num [U]
  simp_rw [fun a : α => dirs_apply_map sm vs (fun v => v a) 0 hz]
  exact (iteratedFDeriv ℝ vs.length F 0).cont.comp
    (continuous_pi fun i => hc _ (vs.get_mem i))

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.line_deriv
#print axioms SelfNormalized.FixedEndpoint.Short.cont_dirs_nil
