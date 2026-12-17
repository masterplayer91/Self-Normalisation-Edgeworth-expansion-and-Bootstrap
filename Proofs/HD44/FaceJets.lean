import HD44.GuardChart
import HD44.StripBand
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}
variable {ω : Weights p C} {j : Fin p} {q : ℝ}

open Winner GaussianPair

/-- Remaining analytic inputs. None of the measurements of coverage or
of a crossing at a sample-dependent rank is a field. -/
structure Jets (P : RowLaw p) (n : ℕ) (q T η a M C B J A L δ H : ℝ) where
  E : Envelope p B
  F : Table E n
  ω : Weights p C
  dom : dominates ω
  reserve : (∑ j,ω.w j) + 1 ≤ C
  control : ∀ x, good P M A δ (E.weights ω) x → Controlled E F x η a
  runs : ∀ x, good P M A δ (E.weights ω) x →
    ∀ ν, ν = Wild45.W₁ ∨ ν = Wild45.W₂ → ArrayFit ν E F x ω η a J A
  poly : Faces n p
  meas : ∀ j, Measurable (poly j)
  U : ∀ j, Majorant ω j H
  paths : ∀ x, good P M A δ (E.weights ω) x → ∀ j,
    Nonempty (PathData P x q (a-h E F x a) (poly j x) (U j))
  population : Sandwich (sample P n) p (region poly) a (L*goalRate n p)
  fourier : StripBound P q T M L poly

theorem smooth_of_jets (cst : Constants η J A L δ) (ha : a ∈ Set.Icc η (1-η))
    (bound : 5*√(8*B) ≤ J) (mc : L^2/2*δ ≤ 1/2)
    (m : motion η T J A L ≤ L^2/2)
    (large : H+4*H*slotC M ≤ L^2/2)
    (small : H*δ + 1024*H*widthGram n p M 4 ^2 ≤ 1/2)
    (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M)
    (std : standardRows P) (loc : Location n p q T)
    (ch : ∀ x : Rows n p, Mill.design P M x → Chart x q η T)
    (reg : ∀ x : Rows n p, Mill.design P M x → Regular P M x)
    (d : Jets P n q T η a M C B J A L δ H) :
    Nonempty (SmoothData P n η a M (C+4*B) J A L δ) := by
  have h0 (x : Rows n p) (ok : good P M A δ (d.E.weights d.ω) x) :=
    h_size d.E d.F d.ω bound (ch x ok.1).energy (d.control x ok)
  have hf (x : Rows n p) (ok : good P M A δ (d.E.weights d.ω) x) (ν : ProbabilityMeasure ℝ)
      (hu : ν = Wild45.W₁ ∨ ν = Wild45.W₂) :=
    control_run d.E d.F d.ω bound (ch x ok.1).energy (d.control x ok) hu (d.runs x ok ν hu)
  refine ⟨⟨d.E.weights d.ω,d.E.dom d.dom,h d.E d.F,g d.E d.F,h0,
    fun x hx => hf x hx _ (.inl rfl),fun x hx => hf x hx _ (.inr rfl),
    region d.poly,d.population,1,le_rfl,guard q T d.poly,fun _ => guard_meas d.meas,
    two_fixed_of_band loc std mom mn d.meas d.fourier cst.lp.le,
    fun j => d.E.weights (bump d.ω d.reserve j),?_⟩⟩
  intro x ok far t near
  have u := reg x ok.1
  have chart := ch x ok.1
  have app := center_of_paths loc.sp u d.E d.poly small large ok.2.2 d.U (d.paths x ok)
  have ac := (levels cst ha (budget_pos le_rfl _ _) ok.2.2 (h0 x ok) near).1
  refine bracket cst ha chart (budget_pos le_rfl _ _) ok.2.2 (h0 x ok)
    m mc app ?_ near
  intro j
  have fj := far j
  rw [guard_eq std u loc chart.gate ac le_rfl app j,bump_budget] at fj
  exact fj

def JetCore (η M κ K b ρ C B J A L δ H τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q (locationCost η K) →
        lowerChart P n M 4 q η →
          Nonempty (Jets P n q (locationCost η K) η a M C B J A L δ H)

end Correction
end HD44.Six
