import MixSplitFacts
import MixSplitBasic
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ}

theorem gauss_offset_moment (p D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
    ∀ n m : ℕ, 0 < n → m ≤ n → ∀ w : State p,
      Integrable (fun z => (1+‖(w+gaussianPart A n m z).1‖)^D) (stdLaw p) ∧
      (∫ z, (1+‖(w+gaussianPart A n m z).1‖)^D ∂stdLaw p) ≤ C*(1+‖w.1‖)^D := by
  obtain ⟨Q,qn,hQ⟩ := gauss_facts (D:ℝ) (by positivity) p
  refine ⟨2^D * (1+p*Q),by positivity,?_⟩
  intro P A std fac n m np mn w
  have mom := (hQ P A std fac).2.2
  let μ := (gaussLaw A : Measure (Vec p))
  let g := fun x : Vec p => 1 + ∑ j, |x j|^(D:ℝ)
  have gd : Integrable g μ :=
    (integrable_const _).add (integrable_finset_sum _ fun j _ => (mom j).1)
  have mg : (∫ x, g x ∂μ) ≤ 1+p*Q := by
    dsimp [g]
    rw [integral_add (integrable_const _) (integrable_finset_sum _ fun j _ => (mom j).1),
      integral_const, integral_finset_sum _ (fun j _ => (mom j).1)]
    simp only [measureReal_univ_eq_one, smul_eq_mul, one_mul]
    exact add_le_add_left ((sum_le_sum (fun j _ => (mom j).2)).trans_eq (by simp)) _
  let C := (2:ℝ)^D * (1+‖w.1‖)^D
  have cp : 0 < C := by unfold C; positivity
  have mp : MeasurePreserving A.mulVec (stdLaw p) μ := ⟨mat_meas A,rfl⟩
  have gm : Measurable g := by unfold g; fun_prop
  have gi := ((mp.integrable_comp gm.aestronglyMeasurable).mpr gd).const_mul C
  have ge : (∫ z, g (A.mulVec z) ∂stdLaw p) = ∫ x, g x ∂μ := by
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable gm.aestronglyMeasurable]
  have bd (z : Vec p) : (1+‖(w+gaussianPart A n m z).1‖)^D ≤ C*g (A.mulVec z) := by
    let y := A.mulVec z
    have hy : ‖y‖ ≤ size y := le_max_right ..
    have one : 1 ≤ size y := le_max_left ..
    have t : 0 ≤ stepSize n := by unfold stepSize; positivity
    have rs : stepSize n * √(m:ℝ) ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show (m:ℝ) ≤ n by exact_mod_cast mn)) t).trans
      rw [stepSize,inv_mul_cancel₀ (by positivity : √(n:ℝ) ≠ 0)]
    have bb : ‖(gaussianPart A n m z).1‖ ≤ size y := by
      simp only [gaussianPart,norm_smul,Real.norm_eq_abs,abs_of_nonneg t,abs_of_nonneg (sqrt_nonneg _)]
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left (norm_nonneg _) rs).trans hy
    have h : 1 + ‖(w+gaussianPart A n m z).1‖ ≤ 2*(1+‖w.1‖)*size y := by
      rw [Prod.fst_add]
      nlinarith [norm_add_le w.1 (gaussianPart A n m z).1,norm_nonneg w.1]
    apply (pow_le_pow_left₀ (by positivity) h D).trans
    rw [mul_pow,mul_pow,← rpow_natCast (size y) D]
    exact mul_le_mul_of_nonneg_left (size_power y (Nat.cast_nonneg D)) cp.le
  have fi : Integrable (fun z => (1+‖(w+gaussianPart A n m z).1‖)^D) (stdLaw p) := by
    apply gi.mono' (by exact ((measurable_const.add (measurable_const.add (part_meas A n m)).fst.norm).pow_const D).aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+‖(w+gaussianPart A n m z).1‖)^D)]
    exact bd z
  refine ⟨fi,(integral_mono fi gi bd).trans ?_⟩
  simp only [Function.comp_apply,integral_const_mul,ge]
  exact (mul_le_mul_of_nonneg_left mg cp.le).trans_eq (by unfold C; ring)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.gauss_offset_moment
