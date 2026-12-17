import HD44.EmpiricalStrips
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

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Winner
variable {X τ : ℝ}
/-- Required constructions for the expansion. The probability inputs are
the two fitted expansions and the population expansion. The face
regularity input is algebraic and involves no probability of a strip. -/
structure EmpiricalData (P : RowLaw p) (n : ℕ) (q η a M C B J A L δ H X : ℝ) where
  E : Envelope p B
  F : Table E n
  ω : Weights p C
  dom : dominates ω
  reserve : (∑ j,ω.w j) + 1 ≤ C
  control : ∀ x, good P M A δ (E.weights ω) x → Controlled E F x η a
  runs : ∀ x, good P M A δ (E.weights ω) x →
    ∀ ν, ν = Wild45.W₁ ∨ ν = Wild45.W₂ → ArrayFit ν E F x ω η a J A
  poly : Faces n p
  U : ∀ j, Majorant ω j H
  paths : ∀ x, good P M A δ (E.weights ω) x → ∀ j,
    Nonempty (PathData P x q (a-h E F x a) (poly j x) (U j))
  population : Sandwich (sample P n) p (region poly) a (L*goalRate n p)
  form : Cubic.Empirical P X poly

def empiricalData (η M κ K b ρ C B J A L δ H X τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q (locationCost η K) →
        lowerChart P n M 4 q η →
          Nonempty (EmpiricalData P n q η a M C B J A L δ H X)

/-- The coefficient bound X is uniform over sample sizes, dimensions,
levels and row laws. -/
def EmpiricalCore (η M κ K b ρ : ℝ) : Prop :=
  ∃ C B H A X : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < H ∧ 1 ≤ A ∧ 1+4*M ≤ X ∧
    ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ),
      ∃ τ : ℝ, 0 < τ ∧ empiricalData η M κ K b ρ C B J A L δ H X τ


theorem polynomial_of_empirical_core (mn : 0 ≤ M)
    (core : EmpiricalCore η M κ K b ρ) :
    PolynomialCore η M κ K b ρ := by
  obtain ⟨C,B,H,A,X,cn,bn,hp,ap,xp,g⟩ := core
  refine ⟨C,B,H,A,3*X,cn,bn,hp,ap,by linarith,?_⟩
  apply g.mono; intro J gj
  apply gj.mono; intro L gl
  apply gl.mono; rintro δ ⟨τ,up,gδ⟩
  refine ⟨τ,up,?_⟩
  intro n p nn pp rs P law a ha q loc low
  obtain ⟨d⟩ := gδ n p rs P law a ha q loc low
  exact ⟨⟨d.E,d.F,d.ω,d.dom,d.reserve,d.control,d.runs,d.poly,d.U,d.paths,d.population,
    Cubic.polynomial_of_empirical mn law.mom loc.small xp d.form⟩⟩

/-- The only remaining construction hypothesis is EmpiricalCore.
The cubic representation refers to Slot.increment itself. There is
no hypothesis concerning Fourier decay, joint crossings or strips. -/
theorem coverage_from_empirical_jets (en : 0 < η) (eu : η < 1/2)
    (mn : 0 ≤ M) (kn : 0 ≤ κ) (kp : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (core : EmpiricalCore η M κ K b ρ) : HD44.Target η M κ K b ρ :=
  coverage_from_polynomial en eu mn kn kp bp ru (polynomial_of_empirical_core mn core)

end Osc
end HD44.Six
