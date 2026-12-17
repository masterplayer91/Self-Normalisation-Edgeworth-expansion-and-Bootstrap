import SelfNormalized.Section833Augment
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


def scalar (a : ι → ℝ) (V : ι → α → ℝ) (x : α) := applySum a (fun j => V j x)

theorem linear_fourth (a y : ι → ℝ) (unit : mass a ≤ 1) :
    applySum a y ^ 4 ≤ fourthMass a y := by
  have c := weighted_cauchy a (fun _ => 1) (fun j => |y j|)
  simp only [one_mul,one_pow,mul_one,sq_abs] at c
  have k := (sq_le_sq.mpr ((contract_abs a (fun j => |y j|) y
    (fun j => le_rfl)).trans (le_abs_self _))).trans c
  have e := k.trans (mul_le_of_le_one_left
    (sum_nonneg (s:=univ) fun j _ => show 0 ≤ |a j| * y j^2 by positivity) unit)
  exact (show applySum a y ^ 4 = (applySum a y ^ 2)^2 by ring).le.trans
    ((pow_le_pow_left₀ (sq_nonneg _) e 2).trans (second_mass a y unit))

theorem linear_projection (a : ι → ℝ) (V : ι → α → ℝ)
    (unit : mass a ≤ 1) (mn : 0 ≤ M)
    (vm : ∀ i, Measurable (V i)) (vi : ∀ i, Integrable (V i) μ)
    (vz : ∀ i, (∫ x, V i x ∂μ) = 0)
    (iv : ∀ i, Integrable (fun x => V i x ^ 4) μ)
    (bv : ∀ i, (∫ x, V i x ^ 4 ∂μ) ≤ M) :
    Projection μ (scalar a V) M ∧ Integrable (scalar a V) μ ∧
      (∫ x, scalar a V x ∂μ) = 0 := by
  have m : Measurable (scalar a V) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (vm i))
  have i (j) : Integrable (fun x => a j*V j x) μ := (vi j).const_mul _
  have u (j) : Integrable (fun x => |a j| * V j x ^ 4) μ := (iv j).const_mul _
  let f (x : α) := ∑ j, |a j| * V j x ^ 4
  have e (x) : scalar a V x ^ 4 ≤ f x := linear_fourth a _ unit
  have h : Integrable f μ := integrable_finset_sum _ (fun j _ => u j)
  have ii : Integrable (fun x => scalar a V x ^ 4) μ := by
    refine h.mono' (m.pow_const 4).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ scalar a V x ^ 4)]
    exact e x
  refine ⟨⟨m,ii,(integral_mono ii h e).trans ?_⟩,integrable_finset_sum _ (fun j _ => i j),?_⟩
  · unfold f
    rw [integral_finset_sum _ (fun j _ => u j)]
    refine (sum_le_sum (s:=univ) (fun j _ => show (∫ x, |a j| * V j x ^ 4 ∂μ) ≤
      |a j| * M from by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (bv j) (abs_nonneg _))).trans ?_
    rw [←sum_mul]
    exact mul_le_of_le_one_left mn unit
  unfold scalar applySum
  rw [integral_finset_sum _ (fun j _ => i j)]
  simp_rw [integral_const_mul,vz,mul_zero]
  simp
#print axioms linear_projection

end OrdinaryWildThreeHalves.Calibration
