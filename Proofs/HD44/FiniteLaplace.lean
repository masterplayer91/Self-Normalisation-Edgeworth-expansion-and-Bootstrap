import HD44.MovingThreshold
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Laplace
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {X : ι → Ω → ℝ} {H w : Ω → ℝ} {k : ℕ} {t : ι → ℝ}

structure Envelope (μ : Measure Ω) (X : ι → Ω → ℝ) (H : Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  pos : ∀ z, 0 ≤ H z
  le : ∀ i z, |X i z| ≤ H z
  int : Integrable (fun z => exp (H z / 4)) μ

def coord (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

def lin (X : ι → Ω → ℝ) (z : Ω) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, X i z • coord i

lemma lin_eval (X : ι → Ω → ℝ) (z : Ω) (t : ι → ℝ) :
    lin X z t = ∑ i, X i z * t i := by
  simp [lin, coord, ContinuousLinearMap.sum_apply]

def val (X : ι → Ω → ℝ) (w : Ω → ℝ) (t : ι → ℝ) (z : Ω) : ℝ :=
  w z * exp (lin X z t)

def transform (μ : Measure Ω) (X : ι → Ω → ℝ) (w : Ω → ℝ) (t : ι → ℝ) :=
  ∫ z, val X w t z ∂μ

def domain (ι : Type) [Fintype ι] := {t : ι → ℝ | (Fintype.card ι : ℝ) * ‖t‖ < 1/8}

lemma domain_open (ι : Type) [Fintype ι] : IsOpen (domain ι) :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_const

lemma poly_exp (k : ℕ) (h v : ℝ) (hp : 0 ≤ h) (hv : v ≤ h / 8) :
    h^k * exp v ≤ (8^k * k.factorial) * exp (h/4) := by
  have j := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp (h/8) (by positivity) k)
  calc
    _ = 8^k * ((h/8)^k * exp v) := by rw [← mul_assoc, ← mul_pow]; ring_nf
    _ ≤ 8^k * ((exp (h/8) * k.factorial) * exp (h/8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul j (exp_le_exp.mpr hv) (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by rw [show h/4 = h/8 + h/8 by ring, exp_add]; ring

namespace Envelope
variable (e : Envelope μ X H)
include e

lemma norm_lin (z : Ω) : ‖lin X z‖ ≤ (Fintype.card ι : ℝ) * H z := by
  have hp := e.pos z
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [lin_eval, mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, H z * ‖u‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (by rw [Real.norm_eq_abs]; exact e.le i z)
        (norm_le_pi_norm u i) (norm_nonneg _) hp
    _ = _ := by simp

lemma exp_le (ht : t ∈ domain ι) (z : Ω) : lin X z t ≤ H z / 8 := by
  change (Fintype.card ι : ℝ) * ‖t‖ < 1/8 at ht
  calc
    _ ≤ ‖lin X z t‖ := le_abs_self _
    _ ≤ _ := (lin X z).le_opNorm t
    _ ≤ _ := mul_le_mul_of_nonneg_right (e.norm_lin z) (norm_nonneg t)
    _ = H z * ((Fintype.card ι : ℝ) * ‖t‖) := by ring
    _ ≤ H z * (1/8) := mul_le_mul_of_nonneg_left ht.le (e.pos z)
    _ = _ := by ring

lemma measurable_val (hw : Measurable w) (t : ι → ℝ) : Measurable (val X w t) := by
  unfold val
  simp only [lin_eval]
  exact hw.mul (Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ =>
    (e.meas i).mul_const _))

lemma intval (hw : Measurable w) (hk : ∀ z, |w z| ≤ H z ^ k)
    (ht : t ∈ domain ι) : Integrable (val X w t) μ := by
  refine (e.int.const_mul ((8:ℝ)^k * k.factorial)).mono' (e.measurable_val hw t).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [val, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (hk z) (exp_pos _).le).trans
    (poly_exp k _ _ (e.pos z) (e.exp_le ht z))

lemma grow (hk : ∀ z, |w z| ≤ H z ^ k) (i : ι) (z : Ω) :
    |w z * X i z| ≤ H z ^ (k+1) := by
  rw [abs_mul, pow_succ]
  exact mul_le_mul (hk z) (e.le i z) (abs_nonneg _) (pow_nonneg (e.pos z) _)


lemma deriv (hw : Measurable w) (hk : ∀ z, |w z| ≤ H z ^ k) (ht : t ∈ domain ι) :
    HasFDerivAt (transform μ X w)
      (∑ i, transform μ X (fun z => w z * X i z) t • coord i) t := by
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp (domain_open ι) t ht
  let D := fun (u : ι → ℝ) (z : Ω) => val X w u z • lin X z
  have hm : Measurable (lin X) :=
    Finset.measurable_sum _ fun i _ => (e.meas i).smul_const (coord i)
  have dm : Measurable (D t) := (e.measurable_val hw t).smul hm
  have fi : ∀ i, Integrable (val X (fun z => w z * X i z) t) μ :=
    fun i => e.intval (hw.mul (e.meas i)) (e.grow hk i) ht
  have eq : D t = fun z => ∑ i, val X (fun r => w r * X i r) t z • coord i := by
    funext z
    change val X w t z • (∑ i, X i z • coord i) = _
    rw [smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_smul]
    congr 1
    unfold val
    ring
  have deq : (∫ z, D t z ∂μ) = ∑ i, transform μ X (fun z => w z * X i z) t • coord i := by
    rw [eq, integral_finset_sum _ (fun i _ => (fi i).smul_const (coord i))]
    simp only [integral_smul_const, transform]
  rw [← deq]
  let c : ℝ := Fintype.card ι * ((8:ℝ)^(k+1) * (k+1).factorial)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := val X w) (F' := D) hε
    (Eventually.of_forall fun u => (e.measurable_val hw u).aestronglyMeasurable)
    (e.intval hw hk ht) dm.aestronglyMeasurable ?_ (e.int.const_mul c) ?_
  · refine Eventually.of_forall fun z u hu => ?_
    change ‖val X w u z • lin X z‖ ≤ c * exp (H z/4)
    refine (norm_smul_le (val X w u z) (lin X z)).trans ?_
    rw [val, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hz := e.pos z
    calc
      _ ≤ (H z^k * exp (lin X z u)) * ((Fintype.card ι : ℝ) * H z) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hk z) (exp_pos _).le) (e.norm_lin z)
          (norm_nonneg _) (by positivity)
      _ = (Fintype.card ι : ℝ) * (H z^(k+1) * exp (lin X z u)) := by ring
      _ ≤ _ := by
        unfold c
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (poly_exp _ _ _ hz (e.exp_le (ball hu) z)) (by positivity)
  · refine Eventually.of_forall fun z u _ => ?_
    simpa only [D, val, smul_smul] using ((lin X z).hasFDerivAt (x := u)).exp.const_mul (w z)

theorem smooth (hw : Measurable w) (hk : ∀ z, |w z| ≤ H z ^ k) (ht : t ∈ domain ι) :
    ContDiffAt ℝ ∞ (transform μ X w) t := by
  rw [contDiffAt_infty]
  intro d
  induction d generalizing k w with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨domain ι, (domain_open ι).mem_nhds ht, fun _ hx =>
      (e.deriv hw hk hx).continuousAt.continuousWithinAt⟩
  | succ d ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun u => ∑ i, transform μ X (fun z => w z * X i z) u • coord i,
      ⟨domain ι, (domain_open ι).mem_nhds ht, fun _ hx => e.deriv hw hk hx⟩, ?_⟩
    exact ContDiffAt.sum fun i _ =>
      (ih (hw.mul (e.meas i)) (e.grow hk i)).smul contDiffAt_const

end Envelope
end Laplace

end HD44.Six.Counts.SparseRank
