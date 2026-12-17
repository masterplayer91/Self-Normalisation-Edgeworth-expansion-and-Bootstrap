import HD44.NormalizedFaces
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
structure PolynomialData (P : RowLaw p) (n : ℕ) (q η a M C B J A L δ H X : ℝ) where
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
  form : Cubic.PolynomialFaces P X poly

def polynomialData (η M κ K b ρ C B J A L δ H X τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q (locationCost η K) →
        lowerChart P n M 4 q η →
          Nonempty (PolynomialData P n q η a M C B J A L δ H X)

/-- The coefficient bound X is uniform over sample sizes, dimensions,
levels and row laws. -/
def PolynomialCore (η M κ K b ρ : ℝ) : Prop :=
  ∃ C B H A X : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < H ∧ 1 ≤ A ∧ 1 ≤ X ∧
    ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ),
      ∃ τ : ℝ, 0 < τ ∧ polynomialData η M κ K b ρ C B J A L δ H X τ

theorem physical_of_polynomial (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (core : PolynomialCore η M κ K b ρ) :
    PhysicalCore η M κ K b ρ := by
  obtain ⟨C,B,H,A,X,cn,bn,hp,ap,xp,g⟩ := core
  let T := locationCost η K
  let W := Cubic.normCost X M
  have xn := zero_le_one.trans xp
  have wn : 0 ≤ W := by unfold W Cubic.normCost;positivity
  have price : 0 ≤ Cubic.price W T := (by norm_num : (0:ℝ) ≤ 2).trans (Cubic.fee_two wn T)
  refine ⟨C,B,H,A,Cubic.price W T,Cubic.strength W T,cn,bn,hp,ap,price,
    (Cubic.strength_pos W T).le,?_⟩
  apply g.mono; intro J gj
  apply gj.mono; intro L gl
  apply gl.mono; rintro δ ⟨τ,up,gδ⟩
  refine ⟨min τ (Cubic.sizeCut W T b ρ),lt_min up (by unfold Cubic.sizeCut;positivity),?_⟩
  intro n p nn pp rs P law a ha q loc low
  obtain ⟨r,u⟩ := lt_min_iff.mp rs
  obtain ⟨d⟩ := gδ n p r P law a ha q loc low
  have scl := Cubic.scale_faces mn law.mom d.form
  exact ⟨⟨d.E,d.F,d.ω,d.dom,d.reserve,d.control,d.runs,d.poly,Cubic.faces_meas scl,d.U,
    d.paths,d.population,Cubic.control bp ru law loc scl u⟩⟩

/-- Conditional on the construction and probability expansions in
PolynomialCore. The frozen-row Fourier calculation is a conclusion. -/
theorem coverage_from_polynomial (en : 0 < η) (eu : η < 1/2)
    (mn : 0 ≤ M) (kn : 0 ≤ κ) (kp : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (core : PolynomialCore η M κ K b ρ) : HD44.Target η M κ K b ρ :=
  coverage_from_physical en eu mn kn kp bp ru (physical_of_polynomial mn bp ru core)

end Osc
end HD44.Six
