import HD44.FaceMotion
import HD44.FitControl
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
open Winner GaussianPair
variable {q : ℝ}

/-- Analytic inputs on the trimmed sample. The second and fourth degree
terms share the same coefficients across the two multiplier laws. -/
structure Arrays (P : RowLaw p) (n : ℕ) (q η a M C B J A L δ cap : ℝ) where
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
  approx : ∀ x, good P M A δ (E.weights ω) x →
    AtCenter q cap L (a-h E F x a) poly x (budget n 0 (E.weights ω) x)
  population : Sandwich (sample P n) p (region poly) a (L*goalRate n p)
  strip : ∀ j, TwoFixed P (gap q poly j) cap L

variable {cap : ℝ}
theorem smooth_of_arrays (cst : Constants η J A L δ) (ha : a ∈ Set.Icc η (1-η))
    (bound : 5*√(8*B) ≤ J) (mc : L^2/2*δ ≤ cap/2) (cu : cap ≤ 1)
    (m : motion η T J A L ≤ L^2/2)
    (ch : ∀ x : Rows n p, Mill.design P M x → Chart x q η T)
    (d : Arrays P n q η a M C B J A L δ cap) :
    Nonempty (SmoothData P n η a M (C+4*B) J A L δ) := by
  have h0 (x : Rows n p) (ok : good P M A δ (d.E.weights d.ω) x) :=
    h_size d.E d.F d.ω bound (ch x ok.1).energy (d.control x ok)
  have hf (x : Rows n p) (ok : good P M A δ (d.E.weights d.ω) x) (ν : ProbabilityMeasure ℝ)
      (hu : ν = Wild45.W₁ ∨ ν = Wild45.W₂) :=
    control_run d.E d.F d.ω bound (ch x ok.1).energy (d.control x ok) hu (d.runs x ok ν hu)
  refine ⟨⟨d.E.weights d.ω,d.E.dom d.dom,h d.E d.F,g d.E d.F,h0,
    fun x hx => hf x hx _ (.inl rfl),fun x hx => hf x hx _ (.inr rfl),
    region d.poly,d.population,cap,cu,gap q d.poly,gap_meas d.meas,d.strip,
    fun j => d.E.weights (bump d.ω d.reserve j),?_⟩⟩
  intro x ok far t near
  refine bracket cst ha (ch x ok.1) (budget_pos le_rfl _ _) ok.2.2 (h0 x ok)
    m mc (d.approx x ok) ?_ near
  intro j
  simpa only [bump_budget] using far j

def ArrayCore (η M κ K b ρ C B J A L δ cap τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q (locationCost η K) →
        lowerChart P n M 4 q η → Nonempty (Arrays P n q η a M C B J A L δ cap)

/-- Reduction only. Neither of the two probability approximations nor the
two-fixed-row strip bound is taken as an axiom. They are fields in ArrayCore. -/
theorem theorem44_of_arrays {τ : ℝ} (cst : Constants η J A L δ)
    (price : Prices η M J (locationCost η K) A δ) (l : 1 ≤ L)
    (eu : η < 1/2) (mn : 0 ≤ M) (cn : 0 ≤ C) (bn : 0 ≤ B) (kn : 0 ≤ κ) (kp : 0 < K)
    (bound : 5*√(8*B) ≤ J) (mc : L^2/2*δ ≤ cap/2) (cu : cap ≤ 1)
    (m : motion η (locationCost η K) J A L ≤ L^2/2)
    (tp : 0 < τ) (core : ArrayCore η M κ K b ρ C B J A L δ cap τ) :
    HD44.Target η M κ K b ρ := by
  apply theorem44_of_smooth cst price l eu mn (show 0 ≤ C+4*B by positivity)
    kn kp (lt_min tp (limit_pos η M K mn))
  intro n p nn pp rs P law a ha
  obtain ⟨rt,rz⟩ := lt_min_iff.mp rs
  obtain ⟨q,loc,_,low⟩ := Mill.select mn cst.eta kn kp law.std law.spec rz
  obtain ⟨d⟩ := core n p rt P law a ha q loc low
  exact smooth_of_arrays cst ha bound mc cu m
    (fun _ reg => chart_of_sample mn cst.eta law.std rz loc low reg) d

end Correction
end HD44.Six
