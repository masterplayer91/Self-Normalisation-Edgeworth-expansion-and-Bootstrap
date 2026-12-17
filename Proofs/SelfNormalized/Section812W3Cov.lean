/-
  (W3), step 3: linearization of the covariance part of the inner correction in the multipliers.
  For any matrix `H` (in use, `H̄ = hessE`), the contraction
  `covPart H w = ½ Σⱼₗ Hⱼₗ (liftCovG(resample x w, t)ⱼₗ - Rⱼₗ)` equals
  `h₀ + Σᵢ βᵢ (wᵢ² - 1)` up to an explicit width `covLin` built from
  * the Taylor remainder of the correlation ratio (`corr_ratio_lin`),
  * the squared multiplier-weighted means `n mⱼ mₗ` (the `L² Āᵢ²` terms of (W2)),
  * the fluctuation of the cubic and quartic lift terms about chosen centres `κX`, `κY`
  (`w3_cov`). The coefficients `βᵢ` are explicit (`w3Beta`).
-/
import SelfNormalized.Section812W3Sums

open Real Finset MeasureTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- The cubic lift term `Σᵢ (aⱼᵢ rₗᵢ + rⱼᵢ aₗᵢ)`. -/
def liftX (y : Rows n p) (t : ℝ) (j l : Fin p) : ℝ :=
  ∑ i, (liftA y id j i * liftR y id t l i + liftR y id t j i * liftA y id l i)

/-- The quartic lift term `Σᵢ rⱼᵢ rₗᵢ`. -/
def liftY (y : Rows n p) (t : ℝ) (j l : Fin p) : ℝ :=
  ∑ i, liftR y id t j i * liftR y id t l i

theorem liftCovG_split (ν : ProbabilityMeasure ℝ) (y : Rows n p) (t : ℝ) (j l : Fin p) :
    liftCovG ν y t j l = ∑ i, liftA y id j i * liftA y id l i +
      (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * liftX y t j l +
      ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * liftY y t j l := by
  unfold liftCovG liftCov liftX liftY
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- The coefficient of `wᵢ² - 1` in `e_jl`. -/
def cW (x : Rows n p) (i : Fin n) (j l : Fin p) : ℝ :=
  dev x i j * dev x i l / Real.sqrt (Q0 x j j * Q0 x l l)

/-- The mean-square part of `e_jl`. -/
def muW (x : Rows n p) (w : Vec n) (j l : Fin p) : ℝ :=
  -(n * (wMean x w j * wMean x w l)) / Real.sqrt (Q0 x j j * Q0 x l l)

theorem eW_split (x : Rows n p) (w : Vec n) (j l : Fin p) (hn : 0 < n) :
    eW x w j l = ∑ i, (w i ^ 2 - 1) * cW x i j l + muW x w j l := by
  unfold eW cW muW
  rw [Q_resample x w j l hn]
  unfold Q0
  set S := Real.sqrt ((∑ i, dev x i j * dev x i j) * ∑ i, dev x i l * dev x i l)
  have h1 : ∑ i, (w i ^ 2 - 1) * (dev x i j * dev x i l / S) =
      (∑ i, w i ^ 2 * (dev x i j * dev x i l) - ∑ i, dev x i j * dev x i l) / S := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]; ring

theorem sum_lin3 (f c1 c2 c3 : Fin n → ℝ) (ρ : ℝ) :
    ∑ i, f i * (c1 i - ρ * (c2 i + c3 i) / 2) =
      ∑ i, f i * c1 i - ρ * (∑ i, f i * c2 i + ∑ i, f i * c3 i) / 2 := by
  have : ∀ i, f i * (c1 i - ρ * (c2 i + c3 i) / 2) =
      f i * c1 i - ρ / 2 * (f i * c2 i) - ρ / 2 * (f i * c3 i) := fun i => by ring
  simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- The multiplier coefficients of the linearization. -/
def w3Beta (x : Rows n p) (H : Matrix (Fin p) (Fin p) ℝ) (i : Fin n) : ℝ :=
  (∑ j, ∑ l, H j l * (cW x i j l - rho0 x j l * (cW x i j j + cW x i l l) / 2)) / 2

/-- The covariance part of the inner correction. -/
def covPart (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (R H : Matrix (Fin p) (Fin p) ℝ)
    (w : Vec n) : ℝ :=
  (∑ j, ∑ l, H j l * (liftCovG ν (resample x w) t j l - R j l)) / 2

/-- The centre `h₀` of the linearization. -/
def w3H0 (ν : ProbabilityMeasure ℝ) (x : Rows n p) (R H κX κY : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (∑ j, ∑ l, H j l * (rho0 x j l - R j l + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * κX j l +
    ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * κY j l)) / 2

/-- Entrywise remainder bound. -/
def w3Ent (x : Rows n p) (w : Vec n) (j l : Fin p) : ℝ :=
  |eW x w j l| * (|eW x w j j| + |eW x w l l|) / 2 +
    8 * |rho0 x j l + eW x w j l| * (eW x w j j ^ 2 + eW x w l l ^ 2) +
    |muW x w j l| + |rho0 x j l| * (|muW x w j j| + |muW x w l l|) / 2

/-- The width of the covariance linearization. -/
def covLin (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (H κX κY : Matrix (Fin p) (Fin p) ℝ)
    (w : Vec n) : ℝ :=
  (∑ j, ∑ l, |H j l| * w3Ent x w j l) / 2 +
    |(∑ j, ∑ l, H j l * ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) * (liftX (resample x w) t j l - κX j l) +
      ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (liftY (resample x w) t j l - κY j l))) / 2|

/-- **(W3) for the covariance part.** -/
theorem w3_cov (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) (R H κX κY : Matrix (Fin p) (Fin p) ℝ)
    (w : Vec n) (hn : 0 < n) (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2) :
    |covPart ν x t R H w - (w3H0 ν x R H κX κY + ∑ i, w3Beta x H i * (w i ^ 2 - 1))| ≤
      covLin ν x t H κX κY w := by
  set μ₃ := ∫ w, w ^ 3 ∂(ν : Measure ℝ)
  set m₄ := ∫ w, w ^ 4 ∂(ν : Measure ℝ)
  -- entrywise decomposition
  set T : Fin p → Fin p → ℝ := fun j l =>
    (rho0 x j l + eW x w j l) / Real.sqrt ((1 + eW x w j j) * (1 + eW x w l l)) -
      (rho0 x j l + eW x w j l - rho0 x j l * (eW x w j j + eW x w l l) / 2)
  have hT : ∀ j l, |T j l| ≤ |eW x w j l| * (|eW x w j j| + |eW x w l l|) / 2 +
      8 * |rho0 x j l + eW x w j l| * (eW x w j j ^ 2 + eW x w l l ^ 2) := fun j l =>
    corr_ratio_lin _ _ _ _ (he j) (he l)
  have hN : ∀ j l, ∑ i, liftA (resample x w) id j i * liftA (resample x w) id l i =
      rho0 x j l + (∑ i, (w i ^ 2 - 1) * cW x i j l) -
        rho0 x j l * ((∑ i, (w i ^ 2 - 1) * cW x i j j) + (∑ i, (w i ^ 2 - 1) * cW x i l l)) / 2 +
        (T j l + muW x w j l - rho0 x j l * (muW x w j j + muW x w l l) / 2) := fun j l => by
    rw [liftA_prod_sum, corr_resample_eq x w j l (hQ j) (hQ l)]
    simp only [T, eW_split x w _ _ hn]
    ring
  have hent : ∀ j l, liftCovG ν (resample x w) t j l - R j l =
      (rho0 x j l - R j l + μ₃ * κX j l + (m₄ - 1) * κY j l) +
      ∑ i, (w i ^ 2 - 1) * (cW x i j l - rho0 x j l * (cW x i j j + cW x i l l) / 2) +
      (T j l + muW x w j l - rho0 x j l * (muW x w j j + muW x w l l) / 2) +
      (μ₃ * (liftX (resample x w) t j l - κX j l) + (m₄ - 1) * (liftY (resample x w) t j l - κY j l)) :=
    fun j l => by
      rw [liftCovG_split, hN, sum_lin3]
      ring
  have hbeta : ∑ i, w3Beta x H i * (w i ^ 2 - 1) =
      (∑ j, ∑ l, H j l * ∑ i, (w i ^ 2 - 1) *
        (cW x i j l - rho0 x j l * (cW x i j j + cW x i l l) / 2)) / 2 := by
    unfold w3Beta
    simp only [div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  set rem : Fin p → Fin p → ℝ := fun j l =>
    T j l + muW x w j l - rho0 x j l * (muW x w j j + muW x w l l) / 2
  set fl : Fin p → Fin p → ℝ := fun j l =>
    μ₃ * (liftX (resample x w) t j l - κX j l) + (m₄ - 1) * (liftY (resample x w) t j l - κY j l)
  have key : covPart ν x t R H w - (w3H0 ν x R H κX κY + ∑ i, w3Beta x H i * (w i ^ 2 - 1)) =
      (∑ j, ∑ l, H j l * rem j l) / 2 + (∑ j, ∑ l, H j l * fl j l) / 2 := by
    have he2 : ∀ j l, H j l * (liftCovG ν (resample x w) t j l - R j l) =
        H j l * (rho0 x j l - R j l + μ₃ * κX j l + (m₄ - 1) * κY j l) +
        H j l * ∑ i, (w i ^ 2 - 1) * (cW x i j l - rho0 x j l * (cW x i j j + cW x i l l) / 2) +
        H j l * rem j l + H j l * fl j l := fun j l => by
      rw [hent]; simp only [rem, fl]; ring
    unfold covPart w3H0
    rw [hbeta]
    simp only [he2, Finset.sum_add_distrib]
    ring
  have hrem : ∀ j l, |rem j l| ≤ w3Ent x w j l := fun j l => by
    have h1 := hT j l
    have h2 : |rho0 x j l * (muW x w j j + muW x w l l) / 2| ≤
        |rho0 x j l| * (|muW x w j j| + |muW x w l l|) / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_add _ _) (abs_nonneg _)) (by norm_num)
    calc |rem j l| ≤ |T j l| + |muW x w j l| +
          |rho0 x j l * (muW x w j j + muW x w l l) / 2| :=
        (abs_sub _ _).trans (add_le_add_right (abs_add _ _) _)
      _ ≤ _ := by unfold w3Ent; linarith
  have hA : |(∑ j, ∑ l, H j l * rem j l) / 2| ≤ (∑ j, ∑ l, |H j l| * w3Ent x w j l) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrem j l) (abs_nonneg _)
  rw [key]
  unfold covLin
  exact (abs_add _ _).trans (add_le_add hA le_rfl)

end Section811
end OrdinaryWildThreeHalves
