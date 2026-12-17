import FaceDerivative
import WickBridge

noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Complex
open scoped BigOperators
open SelfNormalized.Occupancy SelfNormalized.ProjectionDisk
variable {k : ℕ}

theorem shifted_analytic (A : Fin k → Fin k → ℝ) (t : Fin k → ℝ) (E : Set (Fin k→ℝ))
    (x : PairPlane k) (fit : ∀ i, ‖x.2 i‖<1) :
    AnalyticAt ℂ (shiftedEvent A t E) x := by
  have u (j : Fin k) : AnalyticAt ℂ (fun y : PairPlane k => y.1 j) x :=
    ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin k=>ℂ) j).analyticAt _).comp
      ((ContinuousLinearMap.fst ℂ (Plane k) (Plane k)).analyticAt x)
  have v (j : Fin k) : AnalyticAt ℂ (fun y : PairPlane k => y.2 j) x :=
    ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin k=>ℂ) j).analyticAt _).comp
      ((ContinuousLinearMap.snd ℂ (Plane k) (Plane k)).analyticAt x)
  have az (j : Fin k) : AnalyticAt ℂ (fun y : PairPlane k => shift t y.1 y.2 j) x := by
    unfold shift
    apply (u j).sub
    apply analyticAt_const.mul
    apply AnalyticAt.add
    · unfold sqrtCurvature
      apply AnalyticAt.sub
      · apply AnalyticAt.sub _ analyticAt_const
        exact (analyticAt_const.add (v j)).cpow analyticAt_const (Complex.mem_slitPlane_of_norm_lt_one (fit j))
      · simpa only [div_eq_mul_inv] using (v j).mul
          (show AnalyticAt ℂ (fun _ : PairPlane k=>(2:ℂ)⁻¹) x from analyticAt_const)
    · simpa only [div_eq_mul_inv] using (v j).mul
        (show AnalyticAt ℂ (fun _ : PairPlane k=>(2:ℂ)⁻¹) x from analyticAt_const)
  have H : AnalyticAt ℂ (fun y : PairPlane k => lift A (shift t y.1 y.2)) x := by
    apply AnalyticAt.pi
    intro i
    exact Finset.analyticAt_sum _ (fun j _=> analyticAt_const.mul (az j))
  exact (GaussianAnalytic.wick_entire E _ (Set.mem_univ _)).comp H

theorem face_mixed_bound (A : Fin k → Fin k → ℝ) (t : Fin k → ℝ) (E : Set (Fin k→ℝ))
    (hE : MeasurableSet E) {P H r L K : ℝ} (hp : P = (gaussianColumn k).real E)
    (hP : 0<P) (hP1 : P≤1) (hr : 0<r) (hL : L<1) (hH : 0≤H)
    (ht : ∀ i, |t i|≤H) (hK : 0≤K)
    (op : ∀ x : Fin k → ℝ, var (fun i => ∑ j, A i j*x j) ≤ K*var x)
    (scale : (2-Real.log P)*K*L^2 ≤ 1)
    (w : List (Slot k)) (nw : (w.length:ℝ)*r≤L) :
    ‖wordD (shiftedEvent A t E) w 0‖ ≤ (2*Real.exp (3/2)*P) * radiusProduct r H w := by
  apply face_word_derivative A t E hE hp hP hP1 hr hL.le hH ht hK op scale _ w nw
  intro x hx
  apply shifted_analytic
  intro i
  have u : 0 ≤ normSum x.1 := Finset.sum_nonneg fun j _=>norm_nonneg _
  have v : 0 ≤ normSum x.2 := Finset.sum_nonneg fun j _=>norm_nonneg _
  have vi : ‖x.2 i‖≤normSum x.2 := Finset.single_le_sum (fun j _=>norm_nonneg (x.2 j)) (Finset.mem_univ i)
  dsimp only [budget] at hx
  nlinarith [mul_nonneg hH v]

end SelfNormalized.RareGaussian
