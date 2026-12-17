import SelfNormalized.Section822OneChernoff
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

theorem middle4 {α : Type} [MeasurableSpace α]
    (P : ProbabilityMeasure α) {n : ℕ} [NeZero n] (hn : 0 < n)
    (X : α → ℝ) (xm : Measurable X) (M h t₀ t₁ : ℝ)
    (hi : 0 < h) (tpos : 0 < t₀)
    (scaled : t₁^2/(n:ℝ) ≤ h/4)
    (integrableFourth : Integrable (fun y => (X y)^4) (P : Measure α))
    (fourth : (∫ y, (X y)^4 ∂(P : Measure α)) ≤ M)
    {a L H:ℝ} (lp:0≤L) (an:0≤a) (ah:a*h=2*L)
    (me:M/t₀^2≤h/2) (v:(n:ℝ)*(a^2*exp (L/2))*(M/(n:ℝ)^2)≤H):
    (sample P n).real {x | h ≤ ∑ i, middle n t₀ t₁ (X (x i))} ≤
      exp H/exp L := by
  let f := fun y => middle n t₀ t₁ (X y)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have fm : Measurable f :=
    Measurable.ite ((measurableSet_lt measurable_const (continuous_abs.measurable.comp xm)).inter
      (measurableSet_le (continuous_abs.measurable.comp xm) measurable_const)) ((xm.pow_const 2).div_const _) measurable_const
  have fn (y) : 0 ≤ f y := by
    dsimp only [f, middle]; split_ifs <;> positivity
  have fc (y) : f y ≤ h/4 := by
    dsimp only [f, middle]; split_ifs with H
    · apply le_trans _ scaled
      apply div_le_div_of_nonneg_right _ np.le
      nlinarith [sq_abs (X y),mul_nonneg (sub_nonneg.mpr H.2)
        (show 0 ≤ t₁+|X y| by linarith [abs_nonneg (X y)])]
    · linarith
  have fi : Integrable f (P : Measure α) := by
    apply (integrable_const (h/4) : Integrable _ (P : Measure α)).mono' fm.aestronglyMeasurable
    exact ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (fn y)]; exact fc y
  have point (y) : ((n:ℝ)*t₀^2)*f y ≤ (X y)^4 := by
    dsimp only [f, middle]; split_ifs with H
    · have hsq : t₀^2 ≤ (X y)^2 := by
        nlinarith [sq_abs (X y), mul_nonneg (sub_nonneg.mpr H.1.le)
          (show 0 ≤ |X y|+t₀ by linarith [abs_nonneg (X y)])]
      have norm : ((n:ℝ)*t₀^2)*((X y)^2/n) = t₀^2*(X y)^2 := by field_simp; ring
      rw [norm]
      nlinarith [mul_nonneg (sq_nonneg (X y)) (sub_nonneg.mpr hsq)]
    · simpa using (show 0 ≤ (X y)^4 by positivity)
  have mean := (integral_mono (fi.const_mul ((n:ℝ)*t₀^2)) integrableFourth point).trans fourth
  rw [integral_const_mul] at mean
  have mnon : 0 ≤ ∫ y, f y ∂(P : Measure α) := integral_nonneg fn
  have nmean : (n:ℝ)*(∫ y, f y ∂(P : Measure α)) ≤ M/t₀^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos tpos)).mpr
    linarith only [mean, show (n:ℝ)*(∫ y, f y ∂(P : Measure α))*t₀^2 =
      ((n:ℝ)*t₀^2)*(∫ y, f y ∂(P : Measure α)) by ring]

  have v2 : (∫y,f y^2 ∂(P:Measure α))≤M/(n:ℝ)^2:=by
    have fi2:Integrable (fun y=>f y^2) (P:Measure α):=by
      apply (integrable_const ((h/4)^2)).mono' (fm.pow_const 2).aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (fn y) (fc y) 2
    have bound(y):f y^2≤X y^4/(n:ℝ)^2:=by
      unfold f middle
      split
      · rw [div_pow,←pow_mul]
      · rw [zero_pow (by decide:2≠0)];positivity
    have q:=integral_mono fi2 (integrableFourth.div_const ((n:ℝ)^2)) bound
    rw [integral_div] at q
    exact q.trans (div_le_div_of_nonneg_right fourth (sq_nonneg _))
  exact bounded_chernoff P f fm fn fc hi lp an ah (nmean.trans me)
    ((mul_le_mul_of_nonneg_left v2 (by positivity)).trans v)

end OrdinaryWildThreeHalves.EvenFit.One
