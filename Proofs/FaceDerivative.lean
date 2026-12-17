import AnalyticFace

/-! The true mixed derivative on a rare Gaussian event once the local
analyticity of its explicit integral is available. -/
noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Complex
open scoped BigOperators
open SelfNormalized.Occupancy
variable {k : ℕ}

/-- The Euclidean real spectral bound gives the complex budget used on every
contour for the real whitening matrix, without a coordinate-count factor. -/
def lift (A : Fin k → Fin k → ℝ) (z : Plane k) : Plane k :=
  fun i => ∑ j, (A i j : ℂ)*z j

theorem complex_spectral (A : Fin k → Fin k → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (op : ∀ x : Fin k → ℝ, var (fun i => ∑ j, A i j*x j) ≤ K*var x) (z : Plane k) :
    var (fun i=>(lift A z i).re) + var (fun i=>(lift A z i).im) ≤ K*(normSum z)^2 := by
  have re (i : Fin k) : (lift A z i).re = ∑ j, A i j*(z j).re := by
    simp [lift,Complex.re_sum,Complex.mul_re]
  have im (i : Fin k) : (lift A z i).im = ∑ j, A i j*(z j).im := by
    simp [lift,Complex.im_sum,Complex.mul_im]
  simp only [re,im]
  calc
    _ ≤ K*var (fun i=>(z i).re) + K*var (fun i=>(z i).im) := add_le_add (op _) (op _)
    _ = K*(∑ i, ‖z i‖^2) := by
      simp only [←mul_add,var,←Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; linarith [Complex.sq_norm_sub_sq_re (z i)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      calc
        _ ≤ ∑ i, ‖z i‖*normSum z := Finset.sum_le_sum fun i _=>by
          rw [pow_two]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
        _ = _ := by rw [← Finset.sum_mul,pow_two]; rfl

def shiftedEvent (A : Fin k → Fin k → ℝ) (t : Fin k → ℝ) (E : Set (Fin k → ℝ))
    (x : PairPlane k) : ℂ :=
  let z := lift A (shift t x.1 x.2)
  ∫ g in E, wickIntegrand (fun i=>(z i).re) (fun i=>(z i).im) g ∂gaussianColumn k

theorem face_word_derivative (A : Fin k → Fin k → ℝ) (t : Fin k → ℝ) (E : Set (Fin k→ℝ))
    (hE : MeasurableSet E) {P H r L K : ℝ} (hp : P = (gaussianColumn k).real E)
    (hP : 0<P) (hP1 : P≤1) (hr : 0<r) (hL1 : L≤1) (hH : 0≤H)
    (ht : ∀ i, |t i|≤H) (hK : 0≤K)
    (op : ∀ x : Fin k → ℝ, var (fun i => ∑ j, A i j*x j) ≤ K*var x)
    (scale : (2-Real.log P)*K*L^2 ≤ 1)
    (hol : ∀ x : PairPlane k, budget H x.1 x.2 ≤ L → AnalyticAt ℂ (shiftedEvent A t E) x)
    (w : List (Slot k)) (nw : (w.length:ℝ)*r≤L) :
    ‖wordD (shiftedEvent A t E) w 0‖ ≤ (2*Real.exp (3/2)*P) * radiusProduct r H w := by
  rw [← cauchy_word_eq _ hr hH hol _ _ (by simpa [budget,normSum] using nw)]
  exact face_coeff t E hE hp hP hP1 hr hL1 hH ht hK (complex_spectral A hK op) scale w nw

end SelfNormalized.RareGaussian
