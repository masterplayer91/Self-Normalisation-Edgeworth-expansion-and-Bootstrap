import HD44.PopRetShell
import HD44.Mills
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}


def indicatorCost (A : Set (Vec p)) (x : Vec p) : ℝ := if x ∈ A then 0 else 1/2
def kept (A : Set (Vec p)) (X : Rows m p) := (univ.filter fun i => X i ∈ A)

theorem mgf_bad (me : MeasurableSet E) (pr : (P:Measure (Vec p)).real Eᶜ ≤ 1/8) :
    BD (indicatorCost E) ∧ Z (P:Measure (Vec p)) (indicatorCost E) ≤ exp (1/8) := by
  refine ⟨⟨Measurable.ite me measurable_const measurable_const,1,by norm_num,?_⟩,?_⟩
  · intro x
    unfold indicatorCost
    split <;> norm_num [abs_of_nonneg]
  have v : exp (1/2) ≤ 2 := by
    rw [show (1:ℝ)/2 = -(-(1/2)) by ring,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (-(1/2))]
  have u (x : Vec p) : exp (indicatorCost E x) =
      1+Eᶜ.indicator (fun _ => exp (1/2)-1) x := by
    by_cases h : x ∈ E
    · simp [indicatorCost,h]
    · simp [indicatorCost,h]
  unfold Z
  simp_rw [u]
  rw [integral_add (integrable_const _)
    ((integrable_const _).indicator me.compl),integral_indicator me.compl,
    integral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,measureReal_univ_eq_one,one_mul]
  linarith only [mul_le_mul_of_nonneg_left v
    (measureReal_nonneg (μ:=(P:Measure (Vec p))) (s:=Eᶜ)),pr,add_one_le_exp (1/8)]

theorem count_bad (me : MeasurableSet E) (pr : (P:Measure (Vec p)).real Eᶜ ≤ 1/8) (m : ℕ) :
    (sample P m).real {X | 2*(kept E X).card < m} ≤ exp (-(m:ℝ)/8) := by
  obtain ⟨bd,mg⟩ := mgf_bad me pr
  let g : Fin m → Vec p → ℝ := fun _ => indicatorCost E
  let R : Fin m → RowLaw p := fun _ => P
  have bill := prod_mgf (Y:=g) (c:=fun _ => 1/8) R (fun _ => mg)
  have u := exponential_tail R (fun _ => bd) bill ((m:ℝ)/4)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  rw [show (m:ℝ)*(1/8)-m/4 = -(m:ℝ)/8 by ring] at u
  refine le_trans (measureReal_mono ?_) u
  intro X h
  have k : 2*((kept E X).card:ℝ) < m := by
    exact_mod_cast (show 2*(kept E X).card < m from h)
  have v (x : Vec p) : indicatorCost E x = 1/2-(if x ∈ E then 1/2 else 0) := by
    unfold indicatorCost;split <;> ring
  change (m:ℝ)/4 ≤ ∑ i,indicatorCost E (X i)
  simp_rw [v]
  rw [sum_sub_distrib,←sum_filter]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold kept at k
  linarith only [k]

end Osc.Retain
end HD44.Six
