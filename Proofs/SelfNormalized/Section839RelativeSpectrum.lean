import SelfNormalized.Section837Precision
set_option maxHeartbeats 3500000
noncomputable section
namespace WildOrthantGeometry
variable {k : ℕ}
def dot (x y : Vec k) := ∑ i, x i*y i
theorem bil_matrix_vec (H : Matrix (Fin k) (Fin k) ℝ) (x z : Vec k) :
    bil H x z = dot (Matrix.vecMul x H) z := by
  calc
    _ = dotProduct x (H.mulVec z) := by simp [bil,Matrix.mulVec,dotProduct,Finset.mul_sum]
    _ = _ := Matrix.dotProduct_mulVec _ _ _
end WildOrthantGeometry
open MeasureTheory Set Finset Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (bil dot gaussianOrthantMass)

private theorem mixed_symm {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (rs : ∀i j,R i j=R j i)
    (v y : Vec k) : bil R y v=bil R v y := by
  unfold bil; rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [rs j i]; ring

private theorem quadratic_diff {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (rs : ∀i j,R i j=R j i)
    (v y : Vec k) :
    bil R (v-y) (v-y)=bil R v v-2*bil R v y+bil R y y := by
  have h : bil R (v-y) (v-y)=bil R v v-bil R v y-bil R y v+bil R y y := by
    simp only [bil,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]; ring
  rw [h,mixed_symm R rs v y]; ring

private theorem quadratic_scale {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (v : Vec k) (s : ℝ) :
    bil R (s • v) (s • v)=s^2*bil R v v := by
  simp only [bil,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

private theorem inverse_mixed {k : ℕ} (R H : Matrix (Fin k) (Fin k) ℝ) (inv : H*R=1) (x y : Vec k) :
    bil R (Matrix.vecMul x H) y=dot x y := by
  rw [WildOrthantGeometry.bil_matrix_vec,Matrix.vecMul_vecMul,inv,Matrix.vecMul_one]

private theorem inverse_diagonal {k : ℕ} (H : Matrix (Fin k) (Fin k) ℝ) (x : Vec k) :
    dot x (Matrix.vecMul x H)=bil H x x := by
  rw [WildOrthantGeometry.bil_matrix_vec]
  unfold dot; apply sum_congr rfl; intro i _; ring

private theorem inverse_variational {k : ℕ} (R H : Matrix (Fin k) (Fin k) ℝ)
    (rs : ∀i j,R i j=R j i) (inv : H*R=1) (rn : ∀z,bil R z z≥0) (x y : Vec k) :
    2*dot x y-bil R y y≤bil H x x := by
  have q := rn (Matrix.vecMul x H-y)
  rw [quadratic_diff R rs,inverse_mixed R H inv,inverse_mixed R H inv,inverse_diagonal] at q
  linarith

/-- Reversal of a quadratic-form inequality by inversion, including an
arbitrary nonnegative scalar. This statement works directly with row vectors. -/
theorem inverse_form_order {k : ℕ} (R H S F : Matrix (Fin k) (Fin k) ℝ)
    (rs : ∀i j,R i j=R j i) (rinv : H*R=1) (sinv : F*S=1)
    (rn : ∀z,0≤bil R z z) {s : ℝ} (sn : 0≤s) (ord : ∀z,s*bil R z z≤bil S z z) (x : Vec k) :
    s*bil F x x≤bil H x x := by
  let v := Matrix.vecMul x F
  have a := inverse_variational R H rs rinv rn x (s • v)
  rw [quadratic_scale] at a
  have scale : dot x (s • v)=s*dot x v := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl; intro _ _; ring
  have d : dot x v=bil F x x := inverse_diagonal F x
  rw [scale,d] at a
  have e := ord v
  have e' : bil S v v=bil F x x := (inverse_mixed S F sinv x v).trans d
  rw [e'] at e
  nlinarith only [a,mul_le_mul_of_nonneg_left e sn]

private theorem unit_energy {k:ℕ} (z:Vec k) : bil (1:Matrix (Fin k) (Fin k) ℝ) z z=energy z := by
  rw [WildOrthantGeometry.bil_matrix_vec,Matrix.vecMul_one]; simp [dot,energy,sq]

/-- The inverse spectrum needed in the inversion and desmoothing comparisons
is also a consequence of the original spectral bound. -/
theorem population_block_inverse_spectrum {k p:ℕ} (P:ProbabilityMeasure (Vec p))
    {M κ K:ℝ} (data:dataClass P M κ K) (kp:0<κ) (Kp:0<K) (J:Fin k ↪ Fin p) :
    let R:=blockPopulation P J
    let H : Matrix (Fin k) (Fin k) ℝ:=R⁻¹
    R.PosDef ∧ H*R=1 ∧ (∀i j,H i j=H j i) ∧
    ∀z,(1/K)*energy z≤bil H z z ∧ bil H z z≤(1/κ)*energy z := by
  intro R H
  have rs(i j) : R i j=R j i := by
    apply integral_congr_ae; exact ae_of_all _ fun x=>mul_comm (x (J i)) (x (J j))
  have e(z) := population_block_spectrum P data J z
  have pd : R.PosDef := block_positive P data kp J
  have inv : H*R=1 := Matrix.nonsing_inv_mul _ pd.det_pos.ne'.isUnit
  refine ⟨pd,inv,fun i j=>by simpa using pd.inv.1.apply j i,?_⟩
  intro z
  let I : Matrix (Fin k) (Fin k) ℝ := 1
  have isym(i j):I i j=I j i := by simp [I,Matrix.one_apply,eq_comm]
  have ii : I*I=1 := by simp [I]
  have en(v:Vec k):0≤energy v := sum_nonneg fun _ _=>sq_nonneg _
  have rn(v):0≤bil R v v := (mul_nonneg kp.le (en v)).trans (e v).1
  have inon(v):0≤bil I v v := (unit_energy v).symm ▸ en v
  have lo := inverse_form_order R H I I rs inv ii rn (s:=1/K) (by positivity) (fun v=>by
    rw [unit_energy,one_div,←div_eq_inv_mul]; exact (div_le_iff₀ Kp).2 (by simpa [mul_comm] using (e v).2)) z
  have up := inverse_form_order I I R H isym ii inv inon kp.le (fun v=>by rw [unit_energy]; exact (e v).1) z
  rw [unit_energy] at lo up
  refine ⟨lo,?_⟩
  rw [one_div,←div_eq_inv_mul]; exact (le_div_iff₀ kp).2 (by simpa only [mul_comm (bil H z z) κ] using up)

#print axioms population_block_inverse_spectrum
end OrdinaryWildThreeHalves
end
