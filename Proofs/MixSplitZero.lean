import MixSplitStep
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

variable {n : ℕ}

theorem part_fst (k : ℕ) (x : Rows n p) (l : Fin p) :
    (samplePart k x).1 l = stepSize n *
      (∑ j : Fin n, if j.val < k then cutArray x j l else 0) := by
  rw [samplePart,Prod.fst_sum,sum_apply,mul_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp [dataStep,cutArray]

theorem part_snd (k : ℕ) (x : Rows n p) (l : Fin p) :
    (samplePart k x).2 l = (stepSize n)^2 *
      (∑ j : Fin n, if j.val < k then (cutArray x j l)^2 else 0) := by
  rw [samplePart,Prod.snd_sum,sum_apply,mul_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp [dataStep,cutArray]

theorem ratio_eq (d : ℝ → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (k : ℕ) (x : Rows n p) (z : Vec p) :
    (fun j => (samplePart k x + gaussianPart A n (n-k) z).1 j /
      d ((samplePart k x + gaussianPart A n (n-k) z).2 j)) =
    safeHybrid d A k (cutArray x) z := by
  funext j
  have energy : (samplePart k x + gaussianPart A n (n-k) z).2 j =
      columnEnergy k j (cutArray x) / (n:ℝ) := by
    simp only [energy_eq,Prod.snd_add,Pi.add_apply,part_snd,gaussianPart,Pi.smul_apply,
      smul_eq_mul,stepSize,inv_pow,sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [energy]
  simp only [Prod.fst_add,Pi.add_apply,part_fst,gaussianPart,Pi.smul_apply,
    smul_eq_mul,stepSize,safeHybrid,Matrix.mulVec,dotProduct]
  ring

theorem retained_eq {d : ℝ → ℝ}
    {B : Set (Vec p)} (mb : MeasurableSet B)
    (L : ℝ) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (n i k : ℕ) :
    retainedStage d L P A B n i k = residual d L P A B n i k (n-k) 0 := by
  unfold retainedStage residual
  apply integral_congr_ae
  apply ae_of_all; intro x
  let S := {z | safeHybrid d A k (cutArray x) z ∈ B}
  have hm : MeasurableSet S := by
    apply (show Measurable (safeHybrid d A k (cutArray x)) by unfold safeHybrid; fun_prop) mb
  have e (z : Vec p) : accept d B (0 + samplePart k x + gaussianPart A n (n-k) z) =
      S.indicator (1 : Vec p → ℝ) z := by
    rw [zero_add,accept,ratio_eq]
    rfl
  dsimp only
  simp_rw [e]
  exact (integral_indicator_one (μ:=stdLaw p) hm).symm

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.retained_eq
