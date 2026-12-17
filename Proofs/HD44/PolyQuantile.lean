import HD44.SandwichFaces
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Finset (Fin p)} {e : Fin p → ℝ} {φ : Sheet p}

def polyFee (A H K T : ℝ) := H + 4 + layerPrice A K T

theorem RunPoly.mass (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (hv : ν = W₁ ∨ ν = W₂) (pt : padded η t)
    (ap : 2 ≤ A) (rv : goalRate n p ≤ V)
    (sum : ∑ j, expenses F q A j * columnCost Y j ≤ V)
    (data : RunPoly ν Y F q a t A H T κ V s) :
    let c := coeffAt ν (jetH q a) (jetG q a) Y
    (s = 1 → runMass ν Y q t ≤ t+c+polyFee A H K T*V) ∧
    (s = -1 → t+c ≤ runMass ν Y q t + polyFee A H K T*V) := by
  have cl := close_trimmed (regime mn kp (lt_min_iff.mp rs).1).small design mn
    (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨unit,eq,_⟩ := cut_diagonal mn ep kp ku law fac loc lo rs cl pt
  let X := failures (runNumer Y) (moved Y q H V s data.G)
  have xm : ∀ I, MeasurableSet (X ⁻¹' {I}) := by
    apply failures_meas
    · intro j;unfold runNumer numer weighted;fun_prop
    · intro j;have h := data.measurable j;unfold moved;fun_prop
  have u : fittedApprox ν Y q a t ∅ = 1 := by
    unfold fittedApprox addJet
    rw [fitJet_empty,add_zero]
    exact unit
  have bnd := face_sum kp ku law fac loc ap rv (column_nonneg Y) sum xm u data.blocks
  unfold fittedApprox addJet at bnd
  rw [tally_add,fitJet_law,show tally n (diagonal n (trim Y) q t) = t from eq] at bnd
  let R := goalRate n p
  let bad := {w | ¬Control (weighted (trim Y) w) q η T (fee M K T κ * R)} ∪
    {w | ¬nearFaces Y q t H V data.G w}
  have ex : (sample ν n).real bad ≤ 4*goalRate n p + H*V :=
    (measureReal_union_le _ _).trans (add_le_add
      (weighted_failure mn ep kp ku law loc lo rs design hv) data.error)
  have goodw (z : Vec n) (h : z ∉ bad) :=
    sandwich (of_not_not fun no => h (Or.inl no) :
      Control (weighted (trim Y) z) q η T (fee M K T κ * R)) pt
      (of_not_not fun no => h (Or.inr no) : nearFaces Y q t H V data.G z)
  dsimp only [polyFee]
  constructor
  · intro e
    have le : runMass ν Y q t ≤ (4*goalRate n p + H*V) + (sample ν n).real {z | X z = ∅} := by
      refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add ex le_rfl))
      intro z hz
      apply or_iff_not_imp_left.mpr
      intro h
      change failures _ (moved Y q H V s data.G) z = ∅
      subst s
      exact (goodw z h).2 hz
    linarith only [le,rv,(abs_le.mp bnd).2]
  · intro e
    have le : (sample ν n).real {z | X z = ∅} ≤ (4*goalRate n p + H*V) + runMass ν Y q t := by
      refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add ex le_rfl))
      intro z hz
      apply or_iff_not_imp_left.mpr
      intro h
      apply (goodw z h).1
      change failures _ (moved Y q H V s data.G) z = ∅ at hz
      subst s
      exact hz
    linarith only [le,rv,(abs_le.mp bnd).1]

end SparseRank
end Counts
end HD44.Six
