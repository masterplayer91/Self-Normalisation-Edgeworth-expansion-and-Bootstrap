import HD44.GradeSixth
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
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ}
def price (e : ℝ) := 9*exp 1+27*exp 4+18+exp e

structure Graded (μ : Measure Ω) (X Y Z W : Ω → ℂ) (t : Ω → ℝ) (r e : ℝ) : Prop where
  mx : Measurable X
  my : Measurable Y
  mz : Measurable Z
  mw : Measurable W
  mean : (∫ x, X x ∂μ) = 0
  rp : 0 < r
  ru : r ≤ 1/2
  int : Integrable (fun x => t x^6) μ
  mom : (∫ x,t x^6 ∂μ) ≤ r^6
  bounds : ∀ᵐ x ∂μ, 0 ≤ t x ∧ ‖X x‖ ≤ t x ∧ ‖Y x‖ ≤ t x^2 ∧
    ‖Z x‖ ≤ t x^3 ∧ ‖W x‖ ≤ t x^4 ∧ ‖X x+Y x+Z x+W x‖ ≤ e

variable (g : Graded μ X Y Z W t r e)
include g

theorem Graded.moment {m : ℕ} (hm : m ≤ 6) {f : Ω → ℂ}
    (mf : Measurable f) {B : ℝ} (bp : 0 ≤ B)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ B * t x^m) :
    Integrable f μ ∧ ‖∫ x, f x ∂μ‖ ≤ 2*B*r^m := by
  have rp := g.rp
  let z := fun x => B * (r^m+t x^6/r^(6-m))
  have hi : Integrable z μ := ((integrable_const _).add (g.int.div_const _)).const_mul _
  have q : ∀ᵐ x ∂μ, ‖f x‖ ≤ z x := by
    filter_upwards [h,g.bounds] with x hx bx
    have xp := bx.1
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ bp)
    rcases le_total (t x) r with a|a
    · exact (pow_le_pow_left₀ xp a m).trans (le_add_of_nonneg_right (by positivity))
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le a (6-m)) (by positivity)).trans_eq ?_
      rw [←pow_add,Nat.add_sub_of_le hm]
  refine ⟨Integrable.mono' hi mf.aestronglyMeasurable q,(norm_integral_le_of_norm_le hi q).trans ?_⟩
  unfold z
  rw [integral_const_mul,integral_add (integrable_const _) (g.int.div_const _),
    integral_const,measureReal_univ_eq_one,one_smul,integral_div]
  have d : (∫ x,t x^6 ∂μ)/r^(6-m) ≤ r^m := by
    rw [div_le_iff₀ (by positivity),←pow_add,Nat.add_sub_of_le hm]
    exact g.mom
  linarith only [mul_le_mul_of_nonneg_left d bp]

theorem Graded.symbols :
    (Integrable X μ) ∧
    (Integrable (fun x => p2 (X x) (Y x)) μ ∧
      ‖∫ x,p2 (X x) (Y x) ∂μ‖ ≤ (2*r)^2) ∧
    (Integrable (fun x => p3 (X x) (Y x) (Z x)) μ ∧
      ‖∫ x,p3 (X x) (Y x) (Z x) ∂μ‖ ≤ (2*r)^3) ∧
    (Integrable (fun x => p4 (X x) (Y x) (Z x) (W x)) μ ∧
      ‖∫ x,p4 (X x) (Y x) (Z x) (W x) ∂μ‖ ≤ (2*r)^4) ∧
    (Integrable (fun x => p5 (X x) (Y x) (Z x) (W x)) μ ∧
      ‖∫ x,p5 (X x) (Y x) (Z x) (W x) ∂μ‖ ≤ (2*r)^5) := by
  have mx := g.mx
  have my := g.my
  have mz := g.mz
  have mw := g.mw
  have b := g.bounds.mono fun x h => symbol_bounds h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have x' := g.moment (show 1 ≤ 6 by decide) mx zero_le_one
    (g.bounds.mono fun x h => by simpa only [one_mul,pow_one] using h.2.1)
  have a₂ := g.moment (show 2 ≤ 6 by decide)
    (show Measurable (fun x => p2 (X x) (Y x)) by unfold p2;fun_prop) (by norm_num : (0:ℝ) ≤ 2)
    (b.mono fun x h => h.1)
  have a₃ := g.moment (show 3 ≤ 6 by decide)
    (show Measurable (fun x => p3 (X x) (Y x) (Z x)) by unfold p3;fun_prop) (by norm_num : (0:ℝ) ≤ 3)
    (b.mono fun x h => h.2.1)
  have a₄ := g.moment (show 4 ≤ 6 by decide)
    (show Measurable (fun x => p4 (X x) (Y x) (Z x) (W x)) by unfold p4;fun_prop) (by norm_num : (0:ℝ) ≤ 5)
    (b.mono fun x h => h.2.2.1)
  have a₅ := g.moment (show 5 ≤ 6 by decide)
    (show Measurable (fun x => p5 (X x) (Y x) (Z x) (W x)) by unfold p5;fun_prop) (by norm_num : (0:ℝ) ≤ 6)
    (b.mono fun x h => h.2.2.2)
  have rp := g.rp
  exact ⟨x'.1,⟨a₂.1,a₂.2.trans_eq (by ring)⟩,⟨a₃.1,a₃.2.trans (by linarith [pow_pos rp 3])⟩,
    ⟨a₄.1,a₄.2.trans (by linarith [pow_pos rp 4])⟩,⟨a₅.1,a₅.2.trans (by linarith [pow_pos rp 5])⟩⟩

end Weighted

end Cubic
end Uniform
end HD44.Six
