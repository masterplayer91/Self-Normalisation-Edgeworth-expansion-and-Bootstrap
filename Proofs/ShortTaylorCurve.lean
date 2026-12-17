import ShortTaylorCurveBounds
import Row28Continuous
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix ContDiff
open Set (Icc)
variable {p s r n : ℕ} {K : ℝ}
open Block RowCoefficient
variable {F : E r p → ℝ} {C : ℝ}

abbrev Point28 (r p : ℕ) := Rows r p × Choices r

theorem joint_pos28 (l : List (Fin r)) :
    Continuous (fun z : Point28 r p => pos28 l z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuousAt_pi.mpr
  intro i
  let b := fun u : Point28 r p => if i ∈ l then
    (if (z.2 i).1 then (u.2 i).2.val else (0:ℝ)) • ((1:ℝ),u.1 i) else 0
  have cb : Continuous b := by
    unfold b
    split_ifs <;> fun_prop
  apply cb.continuousAt.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (bool_ev28 z.2)] with u hu
  have e : (u.2 i).1 = (z.2 i).1 := hu i
  simp only [pos28,b,lam,e]

theorem joint_v28 (i : Fin r) : Continuous (fun z : Point28 r p => v28 z.1 i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [v28,Pi.single_eq_same]
    fun_prop
  · simp only [v28,Pi.single_eq_of_ne h]
    exact continuous_const

def profile28 (l : List (Fin r)) (w : Choices r) : List (Point28 r p → E r p) :=
  l.flatMap fun i => if (w i).1 then [fun z => v28 z.1 i,fun z => v28 z.1 i]
    else [fun _ => d28 0 i]

theorem profile28_cont (l : List (Fin r)) (w : Choices r)
    (v : Point28 r p → E r p) (hv : v ∈ profile28 l w) : Continuous v := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  split at hi
  · simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hi
    rw [hi]
    exact joint_v28 _
  · simp only [List.mem_singleton] at hi
    rw [hi]
    exact continuous_const

theorem profile28_eq (l : List (Fin r)) (w : Choices r) (z : Point28 r p)
    (h : ∀ i, (z.2 i).1 = (w i).1) :
    (profile28 l w).map (fun g => g z) = vs28 l z.1 0 z.2 := by
  unfold profile28 vs28
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,ih,List.flatMap_cons,h i]
    split <;> rfl

theorem curve28_cont_deriv (sm : ContDiffOn ℝ ∞ F U) (l : List (Fin r)) (k : ℕ) :
    Continuous (fun z : Rows r p × Choices r => iteratedDeriv k (curve28 F l z.1 0 z.2) 0) := by
  have e (z : Point28 r p) : iteratedDeriv k (curve28 F l z.1 0 z.2) 0 =
      coeff28 l z.2 * dirs F (List.replicate k (pos28 l z.1 z.2) ++ vs28 l z.1 0 z.2) 0 := by
    have h : (0:ℝ) • pos28 l z.1 z.2 ∈ U := by norm_num [U]
    simpa only [zero_smul] using line_deriv sm (coeff28 l z.2) (vs28 l z.1 0 z.2) _ h k
  simp_rw [e]
  apply ((coeff_cont28 l).comp continuous_snd).mul
  apply continuous_iff_continuousAt.mpr
  intro z
  let V := List.replicate k (fun z : Point28 r p => pos28 l z.1 z.2) ++ profile28 l z.2
  have cont : ∀ v ∈ V, Continuous v := by
    intro v hv
    rcases List.mem_append.mp hv with a|a
    · rw [(List.mem_replicate.mp a).2]
      exact joint_pos28 _
    · exact profile28_cont _ _ _ a
  apply (cont_dirs_nil V cont sm).continuousAt.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (bool_ev28 z.2)] with u hu
  have h : ∀ i, (u.2 i).1 = (z.2 i).1 := hu
  simp only [V,List.map_append,List.map_replicate,profile28_eq _ _ _ h]

theorem curve28_meas_deriv (sm : ContDiffOn ℝ ∞ F U) (l : List (Fin r)) (k : ℕ) :
    Measurable (fun z : Rows r p × Choices r => iteratedDeriv k (curve28 F l z.1 0 z.2) 0) :=
  (curve28_cont_deriv sm l k).measurable

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.curve28_meas_deriv
