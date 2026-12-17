import HD44.MovingStrip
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
variable {X Y τ : ℝ}

/-- The local conditions are expressed through increments of a face
and its expansion under replacement. No strip or transform estimate
appears as a field. The array and population expansions are separate
inputs. -/
structure Physical (P : RowLaw p) (n : ℕ) [NeZero n] (q T η a M C B J A L δ H b ρ X Y : ℝ)
    (loc : Location n p q T) where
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
  faces : Control P loc poly b ρ X Y

def physical (η M κ K b ρ C B J A L δ H X Y τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, ∀ loc : Location n p q (locationCost η K),
        lowerChart P n M 4 q η →
          Nonempty (Physical P n q (locationCost η K) η a M C B J A L δ H b ρ X Y loc)

theorem jet_core_of_physical (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (xn : 0 ≤ X) (yn : 0 ≤ Y)
    (fee : stripFee (locationCost η K) M b ρ X ≤ L)
    (core : physical η M κ K b ρ C B J A L δ H X Y τ) :
    JetCore η M κ K b ρ C B J A L δ H (min τ
      (min (room M Y (locationCost η K) b ρ) (room M 1 (locationCost η K) b ρ))) := by
  intro n p nn pp rs P law a ha q loc low
  obtain ⟨rt,small⟩ := lt_min_iff.mp rs
  obtain ⟨d⟩ := core n p rt P law a ha q loc low
  exact ⟨⟨d.E,d.F,d.ω,d.dom,d.reserve,d.control,d.runs,d.poly,d.meas,d.U,
    d.paths,d.population,moving_strip mn yn bp ru law loc small xn d.meas d.faces fee⟩⟩

def PhysicalCore (η M κ K b ρ : ℝ) : Prop :=
  ∃ C B H A X Y : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < H ∧ 1 ≤ A ∧ 0 ≤ X ∧ 0 ≤ Y ∧
    ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ),
      ∃ τ : ℝ, 0 < τ ∧ physical η M κ K b ρ C B J A L δ H X Y τ

theorem coverage_from_physical (en : 0 < η) (eu : η < 1/2)
    (mn : 0 ≤ M) (kn : 0 ≤ κ) (kp : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (core : PhysicalCore η M κ K b ρ) :
    HD44.Target η M κ K b ρ := by
  have tp : 1 ≤ locationCost η K := by
    have dp := dens0_pos
    have ip := zero_lt_one.trans_le (intensity_one (η := η) (K := K))
    have sp := level_pos en
    unfold locationCost
    exact (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity))
  refine coverage_from_core en eu mn kn kp ?_
  obtain ⟨C,B,H,A,X,Y,cn,bn,hp,ap,xn,yn,g⟩ := core
  refine ⟨C,B,H,A,cn,bn,hp,ap,?_⟩
  apply g.mono
  intro J gJ
  apply (gJ.and_eventually (eventually_ge_atTop (stripFee (locationCost η K) M b ρ X))).mono
  rintro L ⟨gL,fee⟩
  apply gL.mono
  rintro δ ⟨τ,up,d⟩
  exact ⟨_,lt_min up (lt_min (room_pos mn yn tp bp ru) (room_pos mn zero_le_one tp bp ru)),
    jet_core_of_physical mn bp ru xn yn fee d⟩
end Osc
end HD44.Six
