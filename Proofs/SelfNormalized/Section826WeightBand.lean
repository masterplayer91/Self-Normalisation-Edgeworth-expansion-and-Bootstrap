import SelfNormalized.Section826WeightBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

/-- Pointwise conditions on a Fourier test. The cutoff is only imposed
on the numerator. We use the coordinate maximum norm in both factors. -/
def BandDecay (m k n : ℕ) (H : ℝ) (g : RankPlane p → ℂ) : Prop :=
  Measurable g ∧
    (∀ z, (n:ℝ)^m < ‖z.1‖ → g z = 0) ∧
    ∀ z, ‖z.1‖ ≤ (n:ℝ)^m →
      ‖g z‖ * (1+‖z.2‖)^scatterOrder p ≤ H * (1+‖z.1‖)^k

theorem band_kernel {g : RankPlane p → ℂ} (hn : 0 ≤ H) (bd : BandDecay m k n H g)
    (z : RankPlane p) :
    ‖g z‖ * freqAmp z^12 ≤ H * planeCost p * (1+‖z.1‖)^firstOrder p k * planeKernel z := by
  have pc := planeCost_nn p
  have kn := planeKernel_nn z
  by_cases small : ‖z.1‖ ≤ (n:ℝ)^m
  · have s := bd.2.2 z small
    refine (mul_le_mul_of_nonneg_left (freqAmp_plane z) (norm_nonneg _)).trans ?_
    unfold planeKernel firstOrder
    rw [pow_add, pow_add, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right s
      (by positivity : 0 ≤ planeCost p * (1+‖z.1‖)^12 * (1+‖z.1‖)^planeTail p 1) |>.trans_eq ?_)
    · rw [scatterOrder,pow_add]
      exact le_of_eq (by ac_rfl)
    · ac_rfl
  rw [bd.2.1 z (lt_of_not_ge small), norm_zero, zero_mul]
  positivity

theorem spectral_of_kernel {g : RankPlane p → ℂ} {B : ℝ}
    (mg : Measurable g)
    (ub : ∀ z, ‖g z‖ * freqAmp z^12 ≤ B * planeKernel z * (n:ℝ)^m)
    (db : ∀ z, ‖g z‖ * freqAmp z^12 * exp (-a * firstEnergy z) ≤ B * planeKernel z) :
    spectralWeight volume a m n (B * (∫ z : RankPlane p, planeKernel z) + 1) g := by
  have i := (planeKernel_integrable p).const_mul B
  have j := i.mul_const ((n:ℝ)^m)
  have f : Measurable (fun z => ‖g z‖ * freqAmp z^12) := by
    unfold freqAmp
    fun_prop
  have l : Integrable (fun z => ‖g z‖ * freqAmp z^12) volume := by
    refine j.mono' f.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact ub z
  refine ⟨mg,l, (integral_mono l j ub).trans ?_, ?_⟩
  · rw [integral_mul_const, integral_const_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  refine (integral_mono_of_nonneg ?_ i (Filter.Eventually.of_forall db)).trans ?_
  · filter_upwards with z
    positivity
  rw [integral_const_mul]
  exact le_add_of_nonneg_right zero_le_one

/-- A single constant works for all sample sizes and all tests satisfying the
pointwise band and decay bounds, including tests chosen from the data.
The measure is Lebesgue on the whole rank plane. -/
theorem spectral_of_band (p : ℕ) (ap : 0 < a) (hn : 0 ≤ H) (m k : ℕ) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ g : RankPlane p → ℂ,
      BandDecay m k n H g → spectralWeight volume a (m * firstOrder p k) n U g := by
  let r := firstOrder p k
  let C := (2:ℝ)^r + expCost a r * exp (2*a)
  let B := H * planeCost p * C
  have cp := expCost_pos ap r
  have bn : 0 ≤ H * planeCost p := mul_nonneg hn (planeCost_nn _)
  have pos : 0 ≤ B := by unfold B C; positivity
  have nn : 0 ≤ ∫ z : RankPlane p, planeKernel z := integral_nonneg planeKernel_nn
  refine ⟨B * (∫ z : RankPlane p, planeKernel z) + 1, by positivity, ?_⟩
  intro n inst g bd
  refine spectral_of_kernel bd.1 ?_ ?_
  · intro z
    have kn := planeKernel_nn z
    by_cases small : ‖z.1‖ ≤ (n:ℝ)^m
    · have l : 1 + ‖z.1‖ ≤ 2 * (n:ℝ)^m := by
        have one : (1:ℝ) ≤ (n:ℝ)^m := one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ n))
        linarith
      have u : (1+‖z.1‖)^r ≤ C * (n:ℝ)^(m*r) := by
        refine (pow_le_pow_left₀ (by positivity) l r).trans ?_
        rw [mul_pow,pow_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      refine (band_kernel hn bd z).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left u bn) kn).trans_eq ?_)
      unfold B r
      ac_rfl
    rw [bd.2.1 z (lt_of_not_ge small),norm_zero,zero_mul]
    positivity
  intro z
  have damp : (1+‖z.1‖)^r * exp (-a * firstEnergy z) ≤ C :=
    (first_damped ap r z).trans (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_right (band_kernel hn bd z) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left damp bn)
    (planeKernel_nn z))
  unfold r
  exact le_of_eq (by ac_rfl)

#print axioms spectral_of_band

end SelfNormalized.TwoRunBounds
end
