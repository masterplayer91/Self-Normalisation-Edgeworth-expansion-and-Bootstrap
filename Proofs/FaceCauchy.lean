import RareGaussian

/-! Rare-intersection bounds on the mixed numerator/scatter source contour.
Each variable in the Cauchy estimate represents one labelled occurrence.
In particular repeated coordinate labels incur no additional factorial. -/
noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real
open scoped BigOperators ENNReal
open SelfNormalized.Occupancy SelfNormalized.ProjectionDisk Complex
variable {k : ℕ}
abbrev Plane (k : ℕ) := Fin k → ℂ
def normSum (x : Plane k) := ∑ i, ‖x i‖
def budget (H : ℝ) (u v : Plane k) := normSum u + (1+H)*normSum v
def addSlot (u : Plane k) (i : Fin k) (z : ℂ) : Plane k :=
  fun j => u j + if j=i then z else 0

theorem normSum_add (x : Plane k) (i : Fin k) (z : ℂ) :
    normSum (addSlot x i z) ≤ normSum x + ‖z‖ := by
  unfold normSum addSlot
  calc
    _ ≤ ∑ j, (‖x j‖+‖if j=i then z else 0‖) := Finset.sum_le_sum fun j _=>norm_add_le _ _
    _ = _ := by simp [Finset.sum_add_distrib,apply_ite norm]

def shift (t : Fin k → ℝ) (u v : Plane k) : Plane k :=
  fun i => u i - t i * (sqrtCurvature (v i) + v i / 2)

private theorem displacement_norm (H : ℝ) (hH : 0 ≤ H) (t : Fin k → ℝ)
    (ht : ∀ i, |t i| ≤ H) (u v : Plane k) (hb : budget H u v ≤ 1) :
    normSum (shift t u v) ≤ budget H u v := by
  have hu : 0 ≤ normSum u := Finset.sum_nonneg fun j _=>norm_nonneg _
  have hv : 0 ≤ normSum v := Finset.sum_nonneg fun j _=>norm_nonneg _
  have h1 : normSum v ≤ 1 := by dsimp [budget] at hb; nlinarith [mul_nonneg hH hv]
  have hc (i : Fin k) : ‖sqrtCurvature (v i)+v i/2‖ ≤ ‖v i‖ := by
    have hi : ‖v i‖ ≤ normSum v := Finset.single_le_sum (f:=fun j=>‖v j‖)
      (fun j _=>norm_nonneg _) (Finset.mem_univ i)
    have hsq := sqrtCurvature_bound (v i)
    have htri := norm_add_le (sqrtCurvature (v i)) (v i/2)
    rw [norm_div, Complex.norm_ofNat] at htri
    nlinarith [mul_nonneg (norm_nonneg (v i)) (sub_nonneg.mpr (hi.trans h1))]
  calc
    _ ≤ ∑ i, (‖u i‖+H*‖v i‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sub_le _ _).trans
      apply add_le_add_left
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (ht i) (hc i) (norm_nonneg _) hH
    _ ≤ _ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,budget,normSum]; unfold normSum at hv; linarith

/-- Independent complex variables are passed through the successive Cauchy integrals
even when two of their source labels agree. -/
def multiCoeff (F : Plane k → Plane k → ℂ) (r H : ℝ) :
    List (Fin k ⊕ Fin k) → Plane k → Plane k → ℂ
  | [], u, v => F u v
  | .inl j :: w, u, v =>
      diskCoeff (fun z => multiCoeff F r H w (addSlot u j z) v) r 1
  | .inr j :: w, u, v =>
      diskCoeff (fun z => multiCoeff F r H w u (addSlot v j z)) (r/(1+H)) 1

def radiusProduct (r H : ℝ) : List (Fin k ⊕ Fin k) → ℝ
  | [] => 1
  | .inl _ :: w => radiusProduct r H w * r⁻¹
  | .inr _ :: w => radiusProduct r H w * (r/(1+H))⁻¹

theorem multiCoeff_bound (F : Plane k → Plane k → ℂ) {r H M L : ℝ}
    (hr : 0<r) (hH : 0≤H) (hF : ∀ u v, budget H u v ≤ L → ‖F u v‖ ≤ M)
    (w : List (Fin k ⊕ Fin k)) (u v : Plane k)
    (hb : budget H u v + (w.length : ℝ)*r ≤ L) :
    ‖multiCoeff F r H w u v‖ ≤ M * radiusProduct r H w := by
  have hpos : 0 < 1+H := by linarith
  induction w generalizing u v with
  | nil => simpa [multiCoeff,radiusProduct] using hF u v (by simpa using hb)
  | cons slot w ih =>
    cases slot with
    | inl i =>
      apply (diskCoeff_bound hr (C := M*radiusProduct r H w) ?_ 1).trans_eq
      · simp [radiusProduct,mul_assoc]
      · intro z hz
        have hzn : ‖z‖=r := by simpa [Metric.mem_sphere] using hz
        apply ih
        have hn := normSum_add u i z
        rw [hzn] at hn
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one,budget] at hb ⊢
        linarith
    | inr i =>
      apply (diskCoeff_bound (div_pos hr hpos) (C := M*radiusProduct r H w) ?_ 1).trans_eq
      · simp [radiusProduct,mul_assoc]
      · intro z hz
        have hzn : ‖z‖=r/(1+H) := by simpa [Metric.mem_sphere] using hz
        apply ih
        have hn := mul_le_mul_of_nonneg_left (normSum_add v i z) hpos.le
        rw [hzn,mul_add,mul_div_cancel₀ r hpos.ne'] at hn
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one,budget] at hb ⊢
        linarith

/-- A whitened complex mean shift specified by its actual Gram inverse.
The spectral hypothesis is the quadratic-form bound for this linear map. -/
theorem face_coeff {B : Plane k → Plane k} (t : Fin k → ℝ) (E : Set (Fin k→ℝ))
    (hE : MeasurableSet E) {P H r L K : ℝ} (hp : P = (gaussianColumn k).real E)
    (hP : 0<P) (hP1 : P≤1) (hr : 0<r) (hL1 : L≤1) (hH : 0≤H)
    (ht : ∀ i, |t i| ≤ H) (hK : 0≤K)
    (op : ∀ z, var (fun i=>(B z i).re) + var (fun i=>(B z i).im) ≤ K*(normSum z)^2)
    (scale : (2-Real.log P)*K*L^2 ≤ 1) (w : List (Fin k ⊕ Fin k)) (nw : (w.length:ℝ)*r≤L) :
    ‖multiCoeff (fun u v =>
      ∫ x in E, wickIntegrand (fun i => (B (shift t u v) i).re)
        (fun i => (B (shift t u v) i).im) x ∂gaussianColumn k) r H w 0 0‖
       ≤ (2*Real.exp (3/2)*P) * radiusProduct r H w := by
  apply multiCoeff_bound _ hr hH
  · intro u v hb
    apply bounded_wick _ _ _ hE hp hP hP1
    have d := (displacement_norm H hH t ht u v (hb.trans hL1)).trans hb
    have d0 : 0 ≤ normSum (shift t u v) := Finset.sum_nonneg fun i _=>norm_nonneg _
    have e0 : 0 ≤ 2-Real.log P := by have hl := Real.log_nonpos hP.le hP1; linarith
    calc
      _ ≤ (2-Real.log P)*(K*(normSum (shift t u v))^2) :=
        mul_le_mul_of_nonneg_left (op _) e0
      _ ≤ (2-Real.log P)*K*L^2 := by rw [mul_assoc]; gcongr
      _ ≤ _ := scale
  · simpa [budget,normSum] using nw

end SelfNormalized.RareGaussian
