import MixR28Average
import MixSplitInject
import MixSmoothUniform
import MixBoundDefs
/-! Horizontal slices of the smoothed bounded component inherit exponential
bounds uniformly in the second coordinates, with an integrable vertical factor. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

def rowLift (p : ℕ) : Vec p →L[ℝ] Vec (p+p) :=
  ContinuousLinearMap.pi (Fin.append (fun i : Fin p => ContinuousLinearMap.proj (R:=ℝ)
    (φ:=fun _ : Fin p => ℝ) i) (fun _ : Fin p => 0))

theorem rowLift_eq (x y : Vec p) :
    rowLift p x + Fin.append (0:Vec p) y = Fin.append x y := by
  funext i
  refine Fin.addCases (m:=p) (n:=p) ?_ ?_ i
  · intro j
    simp [rowLift,Fin.append_left]
  · intro j
    simp only [rowLift,ContinuousLinearMap.pi_apply,Fin.append_right,Pi.add_apply,ContinuousLinearMap.zero_apply,zero_add]

theorem rowLift_norm (p : ℕ) : ‖rowLift p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  refine Fin.addCases (m:=p) (n:=p) ?_ ?_ i
  · intro j
    simpa [rowLift,Fin.append_left] using norm_le_pi_norm x j
  · intro j
    simp only [rowLift,ContinuousLinearMap.pi_apply,Fin.append_right,Pi.add_apply,ContinuousLinearMap.zero_apply,zero_add]
    simp

def decay (x : Vec p) := exp (-(∑ j, |x j|))

theorem decay_int (p : ℕ) : Integrable (decay (p:=p)) := by
  have one : Integrable (fun x : ℝ => exp (-|x|)) := by
    have a : IntegrableOn (fun x : ℝ => exp (-|x|)) (Set.Ioi 0) := by
      apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
      intro x hx
      simp [abs_of_pos (show 0 < x from hx)]
    have b : IntegrableOn (fun x : ℝ => exp (-|x|)) (Set.Iic 0) := by
      apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
      intro x hx
      simp [abs_of_nonpos (show x ≤ 0 from hx)]
    simpa using (b.union a)
  have e : decay (p:=p) = fun x : Vec p => ∏ i, exp (-|x i|) := by
    funext x
    rw [decay,← Real.exp_sum,Finset.sum_neg_distrib]
  rw [e]
  exact Integrable.fintype_prod (f:=fun _ : Fin p => fun x : ℝ => exp (-|x|)) (fun _ => one)

theorem decay_norm (x : Vec p) : decay x ≤ exp (-‖x‖) := by
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact single_le_sum (f:=fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem decay_split (x y : Vec p) : decay (Fin.append x y) = decay x * decay y := by
  simp only [decay,Fin.sum_univ_add,Fin.append_left,Fin.append_right,neg_add,Real.exp_add]

theorem strong_slice {f : Vec (p+p) → ℝ} (hn : 0 ≤ C) (hf : Smooth.Strong k C f) (y : Vec p) :
    ContDiff ℝ (k:ℕ) (fun x : Vec p => f (Fin.append x y)) ∧
    ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (fun z : Vec p => f (Fin.append z y)) x‖ ≤
      C*decay y * exp (-‖x‖) := by
  let g := fun z => f (z + Fin.append (0:Vec p) y)
  have hg : ContDiff ℝ (k:ℕ) g := hf.1.comp (contDiff_id.add contDiff_const)
  have e : (fun x : Vec p => f (Fin.append x y)) = g ∘ rowLift p := by
    funext x
    simp [g,rowLift_eq]
  rw [e]
  refine ⟨hg.comp (rowLift p).contDiff,?_⟩
  intro i ik x
  rw [(rowLift p).iteratedFDeriv_comp_right hg _ (by exact_mod_cast ik : (i:WithTop ℕ∞) ≤ k)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
  have h : (∏ _ : Fin i, ‖rowLift p‖) ≤ 1 := by
    rw [prod_const]
    exact pow_le_one₀ (norm_nonneg _) (rowLift_norm p)
  apply (mul_le_of_le_one_right (norm_nonneg _) h).trans
  unfold g
  rw [iteratedFDeriv_comp_add_right,rowLift_eq]
  have t : ‖iteratedFDeriv ℝ i f (Fin.append x y)‖ ≤ C*decay (Fin.append x y) :=
    hf.2 i ik _
  apply t.trans
  rw [decay_split,mul_comm (decay x),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay_norm _) (mul_nonneg hn (exp_pos _).le)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.strong_slice
