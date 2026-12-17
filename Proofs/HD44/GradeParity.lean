import HD44.GradeExperiment
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open scoped Classical
namespace Weighted
variable {a b c d f z : ℂ} {r e : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type} [Fintype ι] {X Y Z W : ι → Ω → ℂ} {t : ι → Ω → ℝ} {u : ι → ℝ}

def evenJet (A B C : ι → ℂ) :=
  Complex.exp (∑ i,A i) * (1 + k2 A C + (∑ i,B i)^2/2)

theorem pair_cancel (A B C D : ι → ℂ) :
    (approx A B C D + approx A (-B) C (-D))/2 = evenJet A B C := by
  have hk : k3 A (-B) (-D) = - k3 A B D := by
    rw [k3,k3,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.neg_apply,h3]
    ring
  rw [approx,approx,hk,evenJet]
  simp only [Pi.neg_apply,sum_neg_distrib,keep]
  ring

theorem symbol_reversal (μ : Measure Ω) (X Y Z W : Ω → ℂ) :
    a2 μ (-X) Y = a2 μ X Y ∧ a3 μ (-X) Y (-Z) = -a3 μ X Y Z ∧
    a4 μ (-X) Y (-Z) W = a4 μ X Y Z W ∧ a5 μ (-X) Y (-Z) W = -a5 μ X Y Z W := by
  unfold a2 a3 a4 a5
  rw [←integral_neg,←integral_neg]
  refine ⟨?_,?_,?_,?_⟩ <;> apply integral_congr_ae <;> filter_upwards with x <;>
    simp only [Pi.neg_apply,p2,p3,p4,p5] <;> ring

theorem reverse_row {X Y Z W : Ω → ℂ} {t : Ω → ℝ}
    (g : Graded μ X Y Z W t r e)
    (h : ∀ᵐ x ∂μ, ‖-X x+Y x+ -Z x+W x‖ ≤ e) :
    Graded μ (-X) Y (-Z) W t r e := by
  refine ⟨g.mx.neg,g.my,g.mz.neg,g.mw,?_,g.rp,g.ru,g.int,g.mom,?_⟩
  · simp only [Pi.neg_apply, integral_neg,g.mean,neg_zero]
  · filter_upwards [g.bounds,h] with x p q
    simp only [Pi.neg_apply,norm_neg]
    exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,q⟩

theorem pair_error (x y a b : ℂ) (h : ‖x-a‖ ≤ r) (g : ‖y-b‖ ≤ r) :
    ‖(x+y)/2 - (a+b)/2‖ ≤ r := by
  rw [show (x+y)/2 - (a+b)/2 = ((x-a)+(y-b))/2 by ring,
    norm_div,Complex.norm_ofNat]
  linarith [norm_add_le (x-a) (y-b)]

end Weighted

end Cubic
end Uniform
end HD44.Six
