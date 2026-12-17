import HD44.MarkLFFaceMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

variable [Fintype ι] [Fintype ι']
variable {Z : Fin n → ℂ} {F : ι → Fin n → ℝ} {T : ι' → Fin n → ℝ}

open Correction
open Counts.SparseRank (noiseSlot order)
variable [NeZero n] [NeZero p] {Y : Rows n p} {I : Finset (Fin p)} {d θ : Vec p}
variable {m D y U G H : ℝ}
set_option linter.unusedSectionVars false

open Counts.SparseRank (fitLinear)

variable {c₀ g τ : ℝ}

variable {N : ℕ} {q : ι → ℕ} {w : Vec n}

/-- Fitted radial signed intersection. The coefficient and incidence hypotheses are
imposed on the real per-face polynomial, before Fourier contraction. -/
theorem face_estimate (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (gn : 0 ≤ G) (hn : 0 ≤ H) (bn : 0 ≤ B) :
    ∃ C g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 → (∀ j, |s j| = 1) →
    ∀ y : ℝ, 0 ≤ y → y ≤ H*√(I.card:ℝ)*√(Dsize n p) →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,1 ≤ q i) → (∀ i,q i ≤ 3) →
    ∀ (a : Fin p → ι → ℝ) (j : ∀ i,Fin (q i) → Fin p × Fin p)
      (ρ : Fin p → ℝ), (∀ r,0 ≤ ρ r) →
      (∀ k,∑ i,|a k i| ≤ B) →
      (∀ r k,∑ i, |a k i| * multiplicity (j i) r ≤ B*ρ r) →
    ‖faceWave Y (pad j) a s θ d y ν -
      lowerTaylor Y (signDir s θ) (signDir s d) y ν (faceCoef n a θ d y) j‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) +
      exp (quadratic Y (signDir s θ)/2 - g*y^2 + C*I.card) * budget Y I ρ M := by
  obtain ⟨C,g,gp,τ,tt,b⟩ := chart_estimate mn kp kn ln gn H (B*(L+1+H))
  refine ⟨C,g,gp,τ,tt,?_⟩
  intro n p hn' hp' rate P Y std law des ν hv I ne io θ d s ht tp hd unit ss y yp yb
    ι inst q qp qs a j ρ rp mass inc
  have lo : |y| ≤ H*√(I.card:ℝ)*(√(Dsize n p))^3 := by
    rw [abs_of_nonneg yp]
    have h : 1 ≤ √(Dsize n p) := by
      simpa using Real.sqrt_le_sqrt (size_lb (n:=n) (p:=p))
    exact yb.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by positivity))
  rw [face_chart Y θ d s y ν a j qs]
  refine b n p rate P Y std law des ν hv I ne io _ _ (sign_on s ht)
    (by rw [sign_norm ss];exact tp) (sign_on s hd) ((sign_norm ss d).trans unit) y lo ι q qp qs
    _ j ρ rp (face_mass a bn hn ln ht tp hd unit yp yb mass) ?_
  intro r
  have mp (i) : 0 ≤ multiplicity (j i) r := by
    unfold multiplicity
    apply sum_nonneg
    intro t _
    split_ifs <;> norm_num
  exact (face_incidence a (mul_nonneg bn (rp r)) hn ln ht tp hd unit yp yb
    _ mp (inc r)).trans_eq (by ring)

end HD44.Six.MarkLF
