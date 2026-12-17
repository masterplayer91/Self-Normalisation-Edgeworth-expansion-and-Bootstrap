import ShortTaylorDecay
/-! Exact identity of the early Gaussian block with the density used for mixed smoothing. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set ProbabilityTheory
open GaussianOrthant (bil)
open Curve (Datum Z normalizer_uniform qnonneg)
open Short (index base coord splitL boundL)
open scoped BigOperators Topology Matrix ContDiff
variable {p s k n m : ℕ} {κ K : ℝ}

namespace Hermite

def scaled (A : Matrix (Fin p) (Fin p) ℝ) (n m : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (stepSize n * √(m:ℝ)) • A

theorem scaled_apply (A : Matrix (Fin p) (Fin p) ℝ) (n m : ℕ) (z : Vec p) :
    (scaled A n m).mulVec z = (stepSize n) • (√(m:ℝ) • A.mulVec z) := by
  funext i
  simp only [scaled,Matrix.mulVec,dotProduct,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    mul_assoc]

theorem scaled_cov (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j, (∑ l, A i l * A j l) = correl P i j)
    (n m : ℕ) :
    (scaled A n m) * (scaled A n m).transpose = ((m:ℝ)/(n:ℝ)) • correl P := by
  have e : A*A.transpose = correl P := by ext i j; exact fac i j
  have a : (stepSize n * √(m:ℝ)) * (stepSize n * √(m:ℝ)) = (m:ℝ)/(n:ℝ) := by
    rw [← sq,mul_pow,stepSize,inv_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),
      div_eq_mul_inv,mul_comm]
  rw [scaled,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,e,a]

theorem scaled_bil (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j, (∑ l,A i l * A j l) = correl P i j)
    (n m : ℕ) (y : Vec p) :
    bil ((scaled A n m)*(scaled A n m).transpose) y y =
      ((m:ℝ)/(n:ℝ)) * ∑ i, ∑ j, y i * correl P i j * y j := by
  rw [scaled_cov P A fac,bil,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_apply,smul_eq_mul]
  ring

def scaledDatum (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (kp : 0 < κ) (Kp : 0 < K)
    (sp : spectralBounds P κ K) (fac : ∀ i j, (∑ l,A i l*A j l) = correl P i j)
    (np : 0 < n) (mn : n ≤ 4*m) (nm : m ≤ n) : Datum p (κ/4) K := by
  let R := (scaled A n m)*(scaled A n m).transpose
  have sn : 0 < (n:ℝ) := by exact_mod_cast np
  have lo : 1/4 ≤ (m:ℝ)/(n:ℝ) := by
    rw [le_div_iff₀ sn]
    have h : (n:ℝ) ≤ 4*m := by exact_mod_cast mn
    linarith
  have hi : (m:ℝ)/(n:ℝ) ≤ 1 := by rw [div_le_one sn]; exact_mod_cast nm
  have sy (i j : Fin p) : R i j = R j i := by
    unfold R
    rw [scaled_cov P A fac]
    change ((m:ℝ)/(n:ℝ)) * correl P i j = ((m:ℝ)/(n:ℝ)) * correl P j i
    simp only [correl,mul_comm]
  have low (y : Vec p) : (κ/4) * qsize y ≤ bil R y y := by
    rw [show R = (scaled A n m)*(scaled A n m).transpose from rfl,scaled_bil P A fac]
    apply le_trans _ (mul_le_mul_of_nonneg_left (sp y).1 (by positivity : 0 ≤ (m:ℝ)/(n:ℝ)))
    have h := mul_le_mul_of_nonneg_right lo (mul_nonneg kp.le (qnonneg y))
    unfold qsize at *
    linarith
  have high (y : Vec p) : bil R y y ≤ K * qsize y := by
    rw [show R = (scaled A n m)*(scaled A n m).transpose from rfl,scaled_bil P A fac]
    apply (mul_le_mul_of_nonneg_left (sp y).2 (by positivity : 0 ≤ (m:ℝ)/(n:ℝ))).trans
    exact mul_le_of_le_one_left (mul_nonneg Kp.le (qnonneg y)) hi
  have k4 : 0 < κ/4 := by positivity
  have b := GaussianOrthant.covariance_precision_bounds R sy k4 Kp low high
  exact ⟨scaled A n m,R⁻¹,Set.univ,0,b.1,MeasurableSet.univ,Curve.precision_entry R _ b.1 k4 low,
    b.2.2.1,b.2.2.2⟩

theorem gauss_integral (d : Datum p κ K) (B : Set (Vec p)) (mb : MeasurableSet B) :
    ((stdLaw p).real (d.A.mulVec ⁻¹' B)) = ∫ z in B, density d z := by
  have e : ((stdLaw p).real (d.A.mulVec ⁻¹' B)) = gaussianBoundary d.A B 0 := by
    simp only [Measure.real,gaussianBoundary,Pi.zero_apply,add_zero,sqrt_one,div_one]
    rfl
  rw [e,PositiveScalar.gaussianBoundary_precision d.A d.H d.inv _ mb]
  unfold density Z shape
  rw [integral_div]

def shiftVertical (n m : ℕ) (w : State p) : State p :=
  w + (0, (stepSize n)^2 • (fun _ => (m:ℝ)))

theorem gaussian_swap (d : Datum p κ K) (A : Matrix (Fin p) (Fin p) ℝ)
    (eq : d.A = scaled A n m) (B : Set (Vec p)) (mb : MeasurableSet B)
    (w u : State p) :
    (∫ z, accept Shield.denom B (u + w + gaussianPart A n m z) ∂stdLaw p) =
    ∫ y, density d y * accept Shield.denom B (u + shiftVertical n m w + (y,0)) := by
  let Q : Vec p → Vec p := fun y j =>
    (u + shiftVertical n m w + (y,0)).1 j / Shield.denom ((u + shiftVertical n m w + (y,0)).2 j)
  let T := Q ⁻¹' B
  have hm : Measurable Q := by
    apply measurable_pi_lambda; intro j
    change Measurable (fun y : Vec p =>
      ((u + shiftVertical n m w).1 j + y j) / Shield.denom ((u + shiftVertical n m w).2 j + 0))
    exact (measurable_const.add (measurable_pi_apply j)).div measurable_const
  have mt : MeasurableSet T := hm mb
  have left : (fun z => accept Shield.denom B (u + w + gaussianPart A n m z)) =
      (d.A.mulVec ⁻¹' T).indicator (1 : Vec p → ℝ) := by
    funext z
    have e : u + w + gaussianPart A n m z = u + shiftVertical n m w + (d.A.mulVec z,0) := by
      rw [eq,scaled_apply,shiftVertical,gaussianPart]
      ext <;> simp [add_assoc]
    rw [e]
    change B.indicator (fun _ => (1:ℝ)) (Q (d.A.mulVec z)) = _
    by_cases h : Q (d.A.mulVec z) ∈ B
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show z ∈ d.A.mulVec ⁻¹' T from h)]
      rfl
    rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (show z ∉ d.A.mulVec ⁻¹' T from h)]
  have right : (fun y => density d y * accept Shield.denom B (u + shiftVertical n m w + (y,0))) =
      T.indicator (density d) := by
    funext y
    change density d y * B.indicator (fun _ => (1:ℝ)) (Q y) = _
    by_cases h : Q y ∈ B
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show y ∈ T from h),mul_one]
    rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (show y ∉ T from h),mul_zero]
  rw [left,right,integral_indicator_one (mt.preimage (mat_meas d.A)),integral_indicator mt]
  exact gauss_integral d T mt

end Hermite
end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.Hermite.gaussian_swap
#print axioms SelfNormalized.FixedEndpoint.Mixed.Hermite.scaledDatum
