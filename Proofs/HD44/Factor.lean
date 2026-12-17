import HD44.Ramp
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
open Wild45 (setAt)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {f : E → ℝ} {Q : Fin n → ProbabilityMeasure E} {Y : Fin n → E → ℝ}
  {g : (Fin n → E) → ℝ} {i : Fin n}

theorem extract (Q : Fin n → ProbabilityMeasure E) (i : Fin n)
    (hf : BD f) (hg : BD g) (ig : ∀ x y, g (setAt i x y) = g x) :
    (∫ x, f (x i)*g x ∂indRows Q) = (∫ y,f y ∂(Q i:Measure E)) * ∫ x,g x ∂indRows Q := by
  have m := (hf.comp (measurable_pi_apply i)).mul hg
  have p := refresh_mp Q i
  have z := (p.integrable_comp m.m.aestronglyMeasurable).mpr (m.int _)
  have r := integral_map (μ:=(indRows Q).prod (Q i:Measure E)) p.measurable.aemeasurable
    m.m.aestronglyMeasurable
  rw [p.map_eq] at r
  simp only [Function.comp_def] at z
  rw [r,integral_prod _ z,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ig,show ∀ y, setAt i x y i = y by simp [setAt],integral_mul_const]

def total (Y : Fin n → E → ℝ) (x : Fin n → E) := ∑ i,Y i (x i)
def rest (Y : Fin n → E → ℝ) (i : Fin n) (x : Fin n → E) :=
  ∑ j ∈ univ.erase i,Y j (x j)
theorem bd_total (m : ∀ j, BD (Y j)) : BD (total Y) :=
  BD.sum (F:=fun j (x : Fin n → E) => Y j (x j)) univ fun j => (m j).comp (measurable_pi_apply j)
theorem bd_rest (m : ∀ j, BD (Y j)) (i) : BD (rest Y i) :=
  BD.sum (F:=fun j (x : Fin n → E) => Y j (x j)) (univ.erase i) fun j => (m j).comp (measurable_pi_apply j)
theorem sum_rest (Y : Fin n → E → ℝ) (i : Fin n) (x : Fin n → E) :
    total Y x = rest Y i x + Y i (x i) :=
  (sum_erase_add _ _ (mem_univ i)).symm
theorem rest_fix (Y : Fin n → E → ℝ) (i : Fin n) (x y) :
    rest Y i (setAt i x y) = rest Y i x := by
  exact sum_congr rfl fun j hj => by simp [setAt,(mem_erase.mp hj).1]

def Z (μ : Measure E) (f : E → ℝ) := ∫ x,exp (f x) ∂μ
def center (μ : Measure E) (f : E → ℝ) := (∫ x,exp (f x)*f x ∂μ) / Z μ f

theorem normal_lower (μ : Measure E) [IsProbabilityMeasure μ] (mf : BD f)
    (fb : ∀ y, |f y| ≤ B) : exp (-B) ≤ Z μ f := by
  simpa [Z] using integral_mono (integrable_const (μ:=μ) (exp (-B))) (mf.ex.int _)
    (fun x => exp_le_exp.mpr (abs_le.mp (fb x)).1)

theorem center_bounds (μ : Measure E) [IsProbabilityMeasure μ] (mf : BD f)
    (fb : ∀ y, |f y| ≤ B) :
    |center μ f| ≤ B ∧ (∫ x,exp (f x)*(f x-center μ f) ∂μ) = 0 := by
  have z := (exp_pos _).trans_le (normal_lower μ mf fb)
  constructor
  · unfold center;rw [abs_div,abs_of_pos z,div_le_iff₀ z,mul_comm B]
    have a := abs_integral_le_integral_abs (μ:=μ) (f:=fun x => exp (f x)*f x)
    unfold Z;rw [←integral_mul_const]
    exact a.trans (integral_mono ((mf.ex.mul mf).int _).abs (mf.ex.int _ |>.mul_const _)
      (fun x => by rw [abs_mul,abs_of_pos (exp_pos _)];exact mul_le_mul_of_nonneg_left (fb x) (exp_nonneg _)))
  · simp_rw [mul_sub]
    rw [integral_sub ((mf.ex.mul mf).int _) ((mf.ex.int _).mul_const _),integral_mul_const]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ z.ne').symm

theorem productZ (Q : Fin n → ProbabilityMeasure E) (Y : Fin n → E → ℝ) :
    Z (indRows Q) (total Y) = ∏ i,Z (Q i:Measure E) (Y i) := by
  unfold Z total
  simp_rw [Real.exp_sum]
  let ms : ∀ _ : Fin n, MeasureSpace E := fun i => ⟨(Q i:Measure E)⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => E)
    (fun i x => exp (Y i x)) ms
    (fun i => inferInstanceAs (SigmaFinite (Q i:Measure E)))

theorem remove_center (Q : Fin n → ProbabilityMeasure E) (m : ∀ i, BD (Y i))
    (hb : ∀ j x,|Y j x| ≤ B) (i : Fin n) (mg : BD g)
    (ig : ∀ x y, g (setAt i x y) = g x) :
    (∫ x, exp (total Y x)*(Y i (x i)-center (Q i:Measure E) (Y i))*g x ∂indRows Q) = 0 := by
  let a := center (Q i:Measure E) (Y i)
  have e (x) : exp (total Y x)*(Y i (x i)-a)*g x =
      (exp (Y i (x i))*(Y i (x i)-a))*(exp (rest Y i x)*g x) := by
    rw [sum_rest Y i,exp_add];ring
  change (∫ x,exp (total Y x)*(Y i (x i)-a)*g x ∂indRows Q) = 0
  simp_rw [e]
  rw [extract Q i ((m i).ex.mul ((m i).sub (BD.const a)))
    ((bd_rest m i).ex.mul mg) (by intro x y;rw [rest_fix,ig]),
    (center_bounds _ (m i) (hb i)).2,zero_mul]
end Mill

end HD44.Six
