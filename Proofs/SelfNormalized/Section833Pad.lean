import SelfNormalized.Section833Price
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {A B L τ : ℝ} {m : ℕ}

/-- Strip width in units of 1 / sqrt D. Here B bounds the normalized
inverse density and L covers both the mesh and the level. -/
def pad (n : ℕ) (D M τ B L W V : ℝ) :=
  B*D*(charge (6*M) M τ*(D/n)+W) + L*B^2*D^2*V + L*(D^3/n)

def padCost (M τ A B K L : ℝ) :=
  B*(charge (6*M) M τ + widthCost M A K τ) + L*B^2*markCost (energy M τ) A K + L

theorem charge_pos (mn : 0 ≤ M) (τ : ℝ) : 0 ≤ charge (6*M) M τ := by
  unfold charge factor
  positivity

theorem pad_price [IsProbabilityMeasure μ] {W V : α → ℝ} (mn : 0 ≤ M)
    (kn : 0 ≤ K) (bn : 0 ≤ B) (ln : 0 ≤ L) (dn : 1 ≤ D)
    (wi : Integrable W μ) (vi : Integrable V μ)
    (we : (∫ x, W x ∂μ) ≤ widthCost M A K τ*(D/n))
    (ve : (∫ x, V x ∂μ) ≤ markCost (energy M τ) A K*(D/n)) :
    Integrable (fun x => pad n D M τ B L (W x) (V x)) μ ∧
    (∫ x, pad n D M τ B L (W x) (V x) ∂μ) ≤ padCost M τ A B K L*(D^3/n) := by
  have dn' : 0 ≤ D := by linarith
  have r : Integrable (fun x => charge (6*M) M τ*(D/n)+W x) μ := (integrable_const (charge (6*M) M τ*(D/n)) (μ:=μ)).add wi
  have t := r.const_mul (B*D)
  have j := vi.const_mul (L*B^2*D^2)
  have ij : Integrable (fun x => B*D*(charge (6*M) M τ*(D/n)+W x) + L*B^2*D^2*V x) μ := t.add j
  refine ⟨ij.add (integrable_const _),?_⟩
  unfold pad
  rw [integral_add ij (integrable_const _),integral_add t j,integral_const_mul,
      integral_const_mul,integral_add (integrable_const _) wi,integral_const,integral_const,
      measureReal_univ_eq_one,one_smul,one_smul]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl we) (by positivity : 0 ≤ B*D))
    (mul_le_mul_of_nonneg_left ve (by positivity : 0 ≤ L*B^2*D^2))) le_rfl) ?_
  have cp := charge_pos mn τ
  have wp : 0 ≤ widthCost M A K τ := by unfold widthCost markCost; positivity
  have x : D^2/(n:ℝ) ≤ D^3/n := div_le_div_of_nonneg_right
      (by nlinarith only [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr dn)]) (Nat.cast_nonneg _)
  have y := mul_le_mul_of_nonneg_left x
      (show 0 ≤ B*(charge (6*M) M τ+widthCost M A K τ) by positivity)
  unfold padCost
  simp only [div_eq_mul_inv] at y ⊢
  linarith only [y]
#print axioms pad_price

end OrdinaryWildThreeHalves.Calibration
