import ShortCenterSmooth
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}
open RowCoefficient
open scoped ContDiff


theorem zclip_apply (n : ℕ) (x : Rows r p) (S : Finset (Fin r)) (i : Fin r) :
    zclip n x S i = if i ∈ S then stepSize n • ((1:ℝ),cutVec (√(n:ℝ)) (x i)) else 0 := by
  simp [zclip,Finset.sum_apply,Pi.single_apply,smul_ite]

theorem first_sq (n : ℕ) (x : Rows r p) (S : Finset (Fin r)) :
    (∑ i, (zclip n x S i).1^2) = S.card * (stepSize n)^2 := by
  have e (i : Fin r) : (zclip n x S i).1^2 = if i ∈ S then stepSize n ^ 2 else 0 := by
    rw [zclip_apply]
    split <;> simp
  simp_rw [e]
  rw [← sum_filter]
  simp

def box (r p : ℕ) : Set (E r p) :=
  Metric.closedBall 0 1 ∩ {u | (∑ i, (u i).1 ^ 2) ≤ 1/2}

theorem box_compact (r p : ℕ) : IsCompact (box r p) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le (f:=fun u : E r p => ∑ i, (u i).1 ^ 2) (by fun_prop) continuous_const)

theorem box_sub : box r p ⊆ U := by
  intro z hz
  have b := hz.1
  rw [Metric.mem_closedBall,dist_zero_right] at b
  have h : (∑ i, (z i).1 ^ 2) ≤ 1/2 := hz.2
  refine ⟨by linarith,fun i j => ?_⟩
  have a := (norm_le_pi_norm z i).trans b
  rw [Prod.norm_def] at a
  have k : |(z i).2 j| ≤ 1 :=
    (norm_le_pi_norm (z i).2 j).trans ((le_max_right ..).trans a)
  linarith

theorem zclip_box (hn : 2*r ≤ n) (np : 0 < n) (x : Rows r p) (S : Finset (Fin r)) :
    zclip n x S ∈ box r p := by
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  have hp : 0 < stepSize n := by unfold stepSize; positivity
  have sp : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast np)
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [zclip_apply]
    split
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,Prod.norm_def]
      have u : ‖cutVec (√(n:ℝ)) (x i)‖ ≤ √(n:ℝ) := (le_max_right ..).trans (cut_size (x i) sp).1
      apply (mul_le_mul_of_nonneg_left (max_le (by simpa using sp : ‖(1:ℝ)‖ ≤ √(n:ℝ)) u) hp.le).trans
      rw [stepSize, inv_mul_cancel₀ (by positivity : √(n:ℝ) ≠ 0)]
    · simp
  · change (∑ i, (zclip n x S i).1^2) ≤ 1/2
    have le : S.card ≤ r := by simpa using card_le_univ S
    have le' : 2*(S.card:ℝ) ≤ n := by exact_mod_cast (show 2*S.card ≤ n by omega)
    rw [first_sq,stepSize,inv_pow,sq_sqrt np'.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ np' (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

theorem zclip_mem (hn : 2*r ≤ n) (np : 0 < n) (x : Rows r p) (S : Finset (Fin r)) :
    zclip n x S ∈ U := box_sub (zclip_box hn np x S)

theorem zclip_measurable (n : ℕ) (S : Finset (Fin r)) :
    Measurable (fun x : Rows r p => zclip n x S) := by
  have cm : Measurable (cutVec (p:=p) (√(n:ℝ))) := by
    apply measurable_pi_lambda; intro k
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply k)
  apply measurable_pi_lambda; intro i
  simp_rw [zclip_apply]
  by_cases hi : i ∈ S
  · simp only [if_pos hi]
    exact measurable_const.smul (measurable_const.prodMk (cm.comp (measurable_pi_apply i)))
  · simp only [if_neg hi]; exact measurable_const

theorem J_bounded (hn : 2*r ≤ n) (np : 0 < n) {F : E r p → ℝ} (smooth : ContDiffOn ℝ ∞ F U) :
    Bounded (J F n) := by
  constructor
  · intro D S
    have ci := (dirs_smooth F smooth (D.map fun a => e a.1 a.2)).continuousOn
    exact (continuousOn_iff_continuous_restrict.mp ci).measurable.comp
      ((zclip_measurable n S).subtype_mk (h:=fun x => zclip_mem hn np x S))
  · intro D S
    have ci := (dirs_smooth F smooth (D.map fun a => e a.1 a.2)).continuousOn
    obtain ⟨C,hC⟩ := (box_compact r p).exists_bound_of_continuousOn (ci.mono box_sub)
    refine ⟨max C 0,le_max_right ..,fun x => ?_⟩
    exact (hC _ (zclip_box hn np x S)).trans (le_max_left ..)
  · intro D S x y eq
    have hz : zclip n x S = zclip n y S := by
      unfold zclip
      apply sum_congr rfl; intro i hi
      rw [eq i hi]
    unfold J; rw [hz]

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.J_bounded
