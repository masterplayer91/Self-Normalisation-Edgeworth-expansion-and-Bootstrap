import HD44.XLinear
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open Uniform.Cubic.Weighted
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ} {r e u h H : ℝ}

variable {A B C D U V : ℂ}


theorem E_neg {E : (Ω → ℂ) →ₗ[ℂ] ℂ} (f : Ω → ℂ) :
    E (fun x => -f x) = -E f := E.map_neg _
/-- The masked term with one empirical third moment survives reversal of
the numerator. The other odd terms cancel. -/
def evenBase (n : ℕ) (A B C : ℂ) :=
  1 + (n:ℂ) * h2 A C + ((n:ℂ)*B)^2/2
def oddSlot (n : ℕ) (B U V : ℂ) :=
  (n:ℂ)*V + ((n:ℂ)*B)*((n:ℂ)*U)

theorem mono_pair (n : ℕ) (A B C D U V : ℂ) :
    (keep (n*B) (n*h2 A (C+U)) (n*h3 A B (D+V)) +
      keep (n*(-B)) (n*h2 A (C-U)) (n*h3 A (-B) (-D+V)))/2 =
      evenBase n A B C + oddSlot n B U V := by
  unfold keep evenBase oddSlot h2 h3
  ring

def cross4 (μ : Measure Ω) (X Z : Ω → ℂ) :=
  expect μ (fun x => X x * Z x)
def cross5 (μ : Measure Ω) (X Y Z : Ω → ℂ) :=
  expect μ (fun x => (X x^2/2 + Y x) * Z x)

theorem sym4 (μ : Measure Ω) (X Y Z W : Ω → ℂ) (mw : expect μ W = 0) :
    expect μ (fun x => p4 (X x) (Y x) (Z x) (W x)) =
       expect μ (fun x => p4 (X x) (Y x) 0 0) + cross4 μ X Z ∧
    expect μ (fun x => p4 (-X x) (Y x) (Z x) (W x)) =
       expect μ (fun x => p4 (X x) (Y x) 0 0) - cross4 μ X Z := by
  simp only [p4,Even.neg_pow (by decide : Even 4),
    neg_sq,neg_mul,mul_zero,add_zero,E_add,E_neg,mw,cross4,sub_eq_add_neg, and_self]

theorem monoJet_pair {t' : Ω → ℝ} (n : ℕ)
    (g : RawGraded μ X Y Z W t r e) (g' : RawGraded μ (-X) Y Z W t' r e)
    (mz : expect μ Z = 0) (mw : expect μ W = 0) :
    (monoJet n μ X Y Z W + monoJet n μ (-X) Y Z W)/2 =
      Complex.exp (n*a2 μ X Y) *
        (evenBase n (a2 μ X Y) (a3 μ X Y Z) (a4 μ X Y 0 0) +
        oddSlot n (a3 μ X Y Z) (cross4 μ X Z) (cross5 μ X Y Z)) := by
  let D := expect μ (fun x => p5 (X x) (Y x) 0 (W x))
  have eq₁ : a2 μ (-X) Y = a2 μ X Y := (symbol_reversal μ X Y Z W).1
  have eq₂ : a3 μ (-X) Y Z = -a3 μ X Y Z := by
    rw [a3,a3,←expect_eq g'.symbols.2.2.1.1,←expect_eq g.symbols.2.2.1.1]
    simp only [p3,E_add,mz,add_zero,Pi.neg_apply]
    rw [←E_add,←E_add,←E_neg]
    congr 1
    funext x
    ring
  have base : Integrable (fun x => p4 (X x) (Y x) 0 0) μ := by
    refine (g.moment (m:=4) (by decide) ?_ (by norm_num : (0:ℝ) ≤ 5) ?_).1
    · exact (show Measurable (fun x => p4 (X x) (Y x) 0 0) from by
        have hx := g.mx; have hy := g.my; unfold p4; fun_prop)
    · filter_upwards [g.bounds] with x hx
      exact (symbol_bounds hx.1 hx.2.1 hx.2.2.1
        (by simpa using pow_nonneg hx.1 3) (by simpa using pow_nonneg hx.1 4)).2.2.1
  have eq₃ := sym4 μ X Y Z W mw
  have eq₄ : a5 μ X Y Z W = D + cross5 μ X Y Z := by
    rw [a5,←expect_eq g.symbols.2.2.2.2.1,cross5,←E_add]
    congr 1
    funext x
    simp only [p5];ring
  have eq₅ : a5 μ (-X) Y Z W = -D + cross5 μ X Y Z := by
    rw [a5,←expect_eq g'.symbols.2.2.2.2.1,cross5,←E_neg,←E_add]
    congr 1
    funext x
    simp only [Pi.neg_apply,p5];ring
  simp only [monoJet,eq₁,eq₂,eq₄,eq₅,a4,Pi.zero_apply,←expect_eq base,
    ←expect_eq g.symbols.2.2.2.1.1,←expect_eq g'.symbols.2.2.2.1.1,
    eq₃.1,eq₃.2,←mul_add,mul_div_assoc,mono_pair]
  simp only [Pi.neg_apply,eq₃.2,mono_pair]

end HD44.Six.Counts.SparseRank.Pop
