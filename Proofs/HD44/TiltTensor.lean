import HD44.StripBand
import HD44.TiltLoss
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

variable {E : Type*} [MeasurableSpace E]

theorem tilt_shift (μ : Measure E) [IsFiniteMeasure μ] (f : E → ℝ) (c : ℝ) :
    μ.tilted (fun x => f x+c) = μ.tilted f := by
  ext S hs
  rw [tilted_apply_eq_ofReal_integral',tilted_apply_eq_ofReal_integral'] <;> try assumption
  apply congrArg ENNReal.ofReal
  simp_rw [exp_add,integral_mul_const,mul_div_mul_right _ _ (exp_pos c).ne']

theorem prod_restrict (Q : Fin n → ProbabilityMeasure E) (Y : Fin n → E → ℝ)
    (s : Fin n → Set E) (ms : ∀ i,MeasurableSet (s i)) :
    (∫ x in Set.univ.pi s,∏ i,Y i (x i) ∂indRows Q) =
      ∏ i,∫ x in s i,Y i x ∂(Q i:Measure E) := by
  classical
  rw [←integral_indicator (MeasurableSet.univ_pi ms)]
  have h : (Set.univ.pi s).indicator (fun x => ∏ i,Y i (x i)) =
      (fun x : Fin n → E => ∏ i,(s i).indicator (Y i) (x i)) := by
    funext x
    by_cases u : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem u]
      exact prod_congr rfl (fun i _ => (Set.indicator_of_mem (u i (Set.mem_univ _)) _).symm)
    rw [Set.indicator_of_not_mem u]
    simp only [Set.mem_univ_pi,not_forall] at u
    obtain ⟨i,hi⟩ := u
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem hi _)).symm
  rw [h]
  simp_rw [←integral_indicator (ms _)]
  let ms₁ : ∀ _ : Fin n, MeasureSpace E := fun i => ⟨(Q i:Measure E)⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => E)
    (fun i => (s i).indicator (Y i)) ms₁
    (fun i => inferInstanceAs (SigmaFinite (Q i:Measure E)))

theorem tilt_pi (Q : Fin n → ProbabilityMeasure E) (Y : Fin n → E → ℝ)
    (bd : ∀ i, BD (Y i)) :
    (indRows Q).tilted (Mill.total Y) =
    Measure.pi (fun i => (Q i:Measure E).tilted (Y i)) := by
  haveI h (i : Fin n) : IsProbabilityMeasure ((Q i:Measure E).tilted (Y i)) :=
    isProbabilityMeasure_tilted ((bd i).ex.int _)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hs)]
  simp_rw [fun i => tilted_apply_eq_ofReal_integral' (μ:=(Q i : Measure E)) (Y i) (hs i)]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
    (fun _ => div_nonneg (exp_pos _).le (integral_exp_pos ((bd i).ex.int _)).le))]
  apply congrArg ENNReal.ofReal
  have e : (fun x => exp (Mill.total Y x) / Z (indRows Q) (Mill.total Y)) =
      (fun x => ∏ i,exp (Y i (x i)) / Z (Q i : Measure E) (Y i)) := by
    funext x
    rw [productZ,Finset.prod_div_distrib,Mill.total,Real.exp_sum]
  exact (congrArg (fun f : (Fin n → E) → ℝ => ∫ x in Set.univ.pi s, f x ∂indRows Q) e).trans
    (prod_restrict Q (fun i x => exp (Y i x) / Z (Q i:Measure E) (Y i)) s hs)
end Osc
end HD44.Six
