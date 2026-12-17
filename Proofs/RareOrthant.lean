import PhysicalFace

/-! Relative bound for the actual Gaussian numerator/scatter derivatives at
every compatible intersection, also beyond the projected Cramér cutoff. -/
noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Matrix Filter
open scoped BigOperators
open SelfNormalized.Occupancy SelfNormalized.Specification
variable {k : ℕ}

def scatterCount : List (Slot k) → ℕ
  | [] => 0
  | .inl _ :: w => scatterCount w
  | .inr _ :: w => scatterCount w+1

theorem radii_eq (r H : ℝ) (w : List (Slot k)) :
    radiusProduct r H w = r⁻¹^w.length * (1+H)^scatterCount w := by
  induction w with
  | nil=>simp [radiusProduct,scatterCount]
  | cons j w ih=>
    cases j <;> simp [radiusProduct,scatterCount,ih,pow_succ,div_eq_mul_inv] <;> ring

theorem rare_orthant_derivatives (A R : Mat k) (fac : A*A.transpose=R)
    (rs : ∀ i j,R i j=R j i) {κ K : ℝ} (hk : 0<κ) (hK : 0<K)
    (lo : ∀ z, κ*var z ≤ GaussianOrthant.bil R z z)
    (hi : ∀ z, GaussianOrthant.bil R z z ≤ K*var z)
    (strict : Fin k→Bool) (t : Fin k→ℝ) {H : ℝ} (hH : 0≤H) (ht : ∀ i, |t i|≤H)
    (w : List (Slot k)) :
    let E := ProjectedSandwich.event strict t
    let P := gaussianBoundary A E 0
    |evalWord (gaussianBoundary A E) w 0| ≤
      2 * exp (3/2) * P *
      (((w.length:ℝ)+1)*sqrt (2+(2-log P)*κ⁻¹))^w.length * (1+H)^scatterCount w := by
  intro E P
  let S := facePreimage A strict t
  have idP : P=(gaussianColumn k).real S := by
    unfold P E S gaussianBoundary facePreimage
    simp [gaussianColumn,Matrix.mulVec,dotProduct,measureReal_def]; rfl
  obtain ⟨ri,bd⟩:=whiten_covariance A R fac rs hk hK lo hi
  have ph := physical_word A (white A R) ri strict t w
  change evalWord (gaussianBoundary A E) w 0 = (wordD (shiftedEvent (white A R) t S) w 0).re at ph
  rw [ph]
  have hP0 : 0≤P := idP ▸ measureReal_nonneg
  have hP1 : P≤1 := idP ▸ measureReal_le_one
  by_cases hp : 0<P
  · let T := 2-Real.log P
    let J := 2+T*κ⁻¹
    let L := (Real.sqrt J)⁻¹
    let r := L/((w.length:ℝ)+1)
    have tp : 1 ≤ T := by have hl := Real.log_nonpos hp.le hP1;dsimp [T];linarith
    have jp : 1 < J := by dsimp [J];have := mul_nonneg (show 0≤T by linarith) (inv_nonneg.mpr hk.le);linarith
    have jr : 1 < Real.sqrt J := by rw [←Real.sqrt_one];exact Real.sqrt_lt_sqrt (by norm_num) jp
    have jpos : 0 < Real.sqrt J := by linarith
    have Lpos : 0<L := inv_pos.mpr jpos
    have L1 : L<1 := inv_lt_one_of_one_lt₀ jr
    have wp : 0<(w.length:ℝ)+1 := by positivity
    have rp : 0<r := div_pos Lpos wp
    have rbudget : (w.length:ℝ)*r ≤ L := by
      dsimp [r];rw [←mul_div_assoc,div_le_iff₀ wp];nlinarith
    have scale : T * κ⁻¹ * L^2 ≤ 1 := by
      dsimp [L]; rw [inv_pow, Real.sq_sqrt (by linarith : 0≤J), ←div_eq_mul_inv,
        div_le_one (by linarith : 0<J)]; dsimp [J]; linarith
    have X := face_mixed_bound (white A R) t S (preimageMeas A strict t) idP hp hP1 rp L1 hH ht
      (inv_nonneg.mpr hk.le) bd scale w rbudget
    have ir : r⁻¹ = ((w.length:ℝ)+1)*Real.sqrt J := by dsimp [r,L];rw [inv_div,div_inv_eq_mul]
    calc
      _ ≤ ‖wordD (shiftedEvent (white A R) t S) w 0‖ := Complex.abs_re_le_norm _
      _ ≤ _ := X.trans_eq (by rw [radii_eq,ir]; dsimp [J,T];ring)
  · have p0 : P=0 := le_antisymm (le_of_not_gt hp) hP0
    have sz : (gaussianColumn k) S=0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (idP.symm.trans p0)
    have fz : shiftedEvent (white A R) t S = 0 := by
      funext x; simp [shiftedEvent,Measure.restrict_eq_zero.mpr sz]
    have dz (j : List (Slot k)) (x : PairPlane k) : wordD 0 j x=0 := by
      induction j generalizing x with
      | nil=>rfl
      | cons i w ih=> simp [wordD,ih]
    simp [fz,dz,p0]

end SelfNormalized.RareGaussian
