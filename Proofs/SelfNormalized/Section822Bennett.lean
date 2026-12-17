import SelfNormalized.Section822Raw
import SelfNormalized.Section818ScatterMGInt
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {T w:ℝ}
def safe (h:Vec p→ℝ) (T:ℝ):Set (Vec p):={x| |h x|≤T}
def kernel (h:Vec p→ℝ) (T w:ℝ) := (safe h T).indicator fun x=>exp (w*h x)
theorem safe_meas (hm:Measurable h) (T:ℝ) : MeasurableSet (safe h T) :=
  measurableSet_le hm.abs measurable_const
theorem kernel_meas (hm:Measurable h) (T w:ℝ) : Measurable (kernel h T w) :=
  (hm.const_mul w).exp.indicator (safe_meas hm T)
theorem kernel_band (h:Vec p→ℝ) (T:ℝ) (wn:0≤w) (x:Vec p) :
    0≤kernel h T w x ∧ kernel h T w x≤exp (w*T) := by
  unfold kernel
  by_cases good:x∈safe h T
  · rw [Set.indicator_of_mem good]
    exact ⟨exp_nonneg _,exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (show |h x|≤T from good)) wn)⟩
  · rw [Set.indicator_of_not_mem good]
    exact ⟨le_rfl,exp_nonneg _⟩

theorem one_kernel (sc:Score P h L) (tn:0≤T) (wn:0≤w) :
    (∫x,kernel h T w x ∂(P:Measure (Vec p))) ≤ exp (exp (w*T)*w^2*L) := by
  let C:=exp (w*T)*w^2
  have cn:0≤C:=by unfold C;positivity
  have e(x):kernel h T w x≤1+w*h x+C*h x^2:=by
    unfold kernel C
    by_cases good:x∈safe h T
    · rw [Set.indicator_of_mem good]
      have b:|w*h x|≤w*T:=by
        rw [abs_mul,abs_of_nonneg wn];exact mul_le_mul_of_nonneg_left good wn
      linarith only [Scatter.exp_second_price b]
    · rw [Set.indicator_of_not_mem good]
      nlinarith only [le_mul_of_one_le_left (sq_nonneg (w*h x))
        (one_le_exp (mul_nonneg wn tn)),sq_nonneg (w*h x+1/2)]
  have i:Integrable (kernel h T w) (P:Measure (Vec p)) := by
    refine (integrable_const (exp (w*T))).mono' (kernel_meas sc.meas T w).aestronglyMeasurable
      (ae_of_all _ fun x=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (kernel_band h T wn x).1]
    exact (kernel_band h T wn x).2
  have a:Integrable (fun x=>1+w*h x) (P:Measure (Vec p)):=
    (integrable_const _).add (sc.int.const_mul _)
  have q:=integral_mono i (a.add (sc.second.int.const_mul C)) e
  erw [integral_add a (sc.second.int.const_mul C),
    integral_add (integrable_const 1) (sc.int.const_mul w),integral_const_mul,sc.zero,
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at q
  apply q.trans
  refine le_trans ?_ (add_one_le_exp _)
  change _≤C*L+1
  linarith only [mul_le_mul_of_nonneg_left sc.second.est cn]

end OrdinaryWildThreeHalves.EvenFit.Signed
