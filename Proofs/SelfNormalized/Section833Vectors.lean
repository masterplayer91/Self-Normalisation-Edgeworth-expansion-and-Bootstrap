import SelfNormalized.Section833Halves
import SelfNormalized.Section833Width
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {p : ℕ}
abbrev Vec (p : ℕ) := Fin p → ℝ

/-- Any deterministic array of quadratic, cubic and linear coefficients
at one reference level. Sparse and repeated labels are permitted. -/
structure Weights (ι : Type*) [Fintype ι] (p : ℕ) where
  i : ι → Fin p
  j : ι → Fin p
  k : ι → Fin p
  q : ι → ℝ
  c : ι → ℝ
  l : Fin p → ℝ
  q1 : mass q ≤ 1
  c1 : mass c ≤ 1
  l1 : mass l ≤ 1

def vectorMean (x : Fin n → Vec p) (j : Fin p) := empirical (fun v => v j) x

structure Moments (P : Measure (Vec p)) (M : ℝ) : Prop where
  mean : ∀ j, (∫ v, v j ∂P) = 0
  int4 : ∀ j, Integrable (fun v => v j ^ 4) P
  mom4 : ∀ j, (∫ v, v j ^ 4 ∂P) ≤ M

variable {P : Measure (Vec p)} [IsProbabilityMeasure P]

theorem Moments.first (s : Moments P M) (j : Fin p) : Integrable (fun v => v j) P := by
  refine square_to_int (measurable_pi_apply _) ?_
  refine ((s.int4 j).add (integrable_const (1:ℝ))).mono'
    (((measurable_pi_apply _).pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change v j^2 ≤ v j^4+1
  nlinarith only [sq_nonneg (1-v j^2)]

namespace Weights
variable (w : Weights ι p)
def forms : Forms ι (Vec p) :=
  ⟨w.q,w.c,fun a v => v (w.i a),fun a v => v (w.j a),fun a v => v (w.k a),w.q1,w.c1⟩
def lin := scalar w.l (fun j v => v j : Fin p → Vec p → ℝ)

omit [IsProbabilityMeasure P] in
theorem marginal (s : Moments P M) : w.forms.Marginal P M :=
  ⟨fun _ => measurable_pi_apply _,fun _ => measurable_pi_apply _,fun _ => measurable_pi_apply _,
   fun _ => s.int4 _,fun _ => s.int4 _,fun _ => s.int4 _,fun _ => s.mom4 _,
   fun _ => s.mom4 _,fun _ => s.mom4 _⟩

theorem centered (s : Moments P M) : Centered w.forms P :=
  ⟨fun _ => ⟨s.first _,s.mean _⟩,fun _ => ⟨s.first _,s.mean _⟩,fun _ => ⟨s.first _,s.mean _⟩⟩

theorem projection (s : Moments P M) (mn : 0 ≤ M) :
    Projection P w.lin M ∧ Integrable w.lin P ∧ (∫ x, w.lin x ∂P)=0 :=
  linear_projection w.l (fun j (v : Vec p) => v j) w.l1 mn (fun _ => measurable_pi_apply _)
    s.first s.mean s.int4 s.mom4

theorem mean_map (n : ℕ) : MeanMap w.forms w.lin (vectorMean (n:=n)) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro x
  unfold lin scalar applySum vectorMean empirical
  rw [sum_comm (s:=univ (α:=Fin n)),sum_div]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,mul_div_assoc]

end Weights

#print axioms Weights.projection
#print axioms Weights.mean_map

end OrdinaryWildThreeHalves.Calibration
