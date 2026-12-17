import HD44.ObservedTaylor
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

open Correction
variable {ξ : Vec n} {j : Fin p} {U : Correction.Faces n p}

/-- Finite-dimensional Fourier estimate. Its event only involves the
polynomial scores. The empty intersection and omitted layers are excluded. -/
def IntegralEstimate (μ : Measure Ω) (D G : Fin p → Ω → ℝ) (n : ℕ) (F : Mat p)
    (q A T κ V : ℝ) (e : Fin p → ℝ) (φ : Sheet p) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    |μ.real {z | ∀ j ∈ I, G j z < D j z} - φ I| ≤ localError n F q A T κ V e I

theorem blocks_of_integrals {D G : Fin p → Ω → ℝ} {ψ : Sheet p}
    (ap : 1 ≤ A) (zn : 0 ≤ Z) (room : Z ≤ A/2)
    (major : ∀ I, I.card ≤ order n p → |φ I| ≤ cover (table F q) Z I)
    (size : JetBound n F q A V e ψ)
    (cmp : IntegralEstimate μ D G n F q A T κ V e (addJet φ ψ)) :
    FaceEstimate μ (failures D G) n F q A T κ V e (addJet φ ψ) := by
  constructor
  · intro I hi
    have ne : I.Nonempty := by
      rw [←card_pos,hi]
      obtain ⟨i,h⟩ := odd_order n p
      omega
    exact (abs_add_le _ _).trans ((add_le_add (major I hi.le)
      (size.major ap ne hi.le)).trans (add_cover ne zn room))
  intro I ne hi
  have e : {z | I ⊆ failures D G z} = {z | ∀ j ∈ I, G j z < D j z} := by
    ext z; simp [Finset.subset_iff,failures]
  rw [e]
  exact cmp I ne hi

structure TrialIntegral (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (ω : Weights p C) (q a t A M S T κ s : ℝ) where
  G : Fin p → Vec n → ℝ
  measurable : ∀ j, Measurable (G j)
  paths : TrialSmooth Y ω q t M S G
  integral : IntegralEstimate (sample ν n) (runNumer Y)
    (moved Y q (trialCost S M) (budget n 0 ω Y) s G) n F q A T κ
    (budget n 0 ω Y) (columnCost Y) (fittedApprox ν Y q a t)

theorem trial_of_integral (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (reg : Regular P M Y) (hv : ν = W₁ ∨ ν = W₂) (pa : padded η t)
    (ap : 1 ≤ A) (room : fittedBase M T κ ≤ A/2)
    (sn : 0 ≤ S) (tiny : goalRate n p < remainderLimit M S)
    (size : JetBound n F q A (budget n 0 ω Y) (columnCost Y) (fitJet Y q a (Wild45.raw ν 4)))
    (test : Nonempty (TrialIntegral ν Y F ω q a t A M S T κ s)) :
    Nonempty (RunPoly ν Y F q a t A (trialCost S M) T κ (budget n 0 ω Y) s) := by
  obtain ⟨g⟩ := test
  have cl := close_trimmed reg.rs reg.reg mn (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨_,_,maj⟩ := cut_diagonal mn ep kp ku law fac loc lo rs cl pa
  have fn : 0 ≤ fittedBase M T κ :=
    mul_nonneg (add_nonneg zero_le_one (block_price_nn kp)) base_nn
  exact ⟨⟨g.G,g.measurable,trial_probability reg hv loc.sp sn
    ((remainder_small mn sn tiny).trans (by norm_num)) g.paths,
    blocks_of_integrals ap fn room maj size g.integral⟩⟩

def DesignIntegrals (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a M K T κ A S J L δ : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ ω Y →
    let V := budget n 0 ω Y
    JetBound n F q A V (columnCost Y) (fitJet Y q a 1) ∧
    ∀ ν, ν = W₁ ∨ ν = W₂ →
      let c := coeffAt ν (jetH q a) (jetG q a) Y
      let d := HD44.Six.scale J 1*V
      let z := fee M K T κ * goalRate n p
      JetBound n F q A V (columnCost Y) (fitJet Y q a (Wild45.raw ν 4)) ∧
      Nonempty (TrialIntegral ν Y F ω q a (a-c-L*V+d+z) A M S T κ 1) ∧
      Nonempty (TrialIntegral ν Y F ω q a (a-c+L*V-d-z) A M S T κ (-1))

theorem fit_of_integrals (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K)
    (cst : Constants η J 1 L δ) (ac : a ∈ Set.Icc η (1-η))
    (ap : 1 ≤ A) (room : fittedBase M T κ ≤ A/2)
    (sn : 0 ≤ S) (tiny : goalRate n p < remainderLimit M S)
    (cost : ∀ j, expenses F q A j ≤ ω.w j) (jl : 2*C+1 ≤ J) (fl : fee M K T κ ≤ L)
    (localFit : DesignIntegrals P n F ω q a M K T κ A S J L δ) :
    Fits P n F ω q a M K T κ A (trialCost S M) J L δ := by
  intro Y ok
  constructor
  · rw [←fitJet_true]
    exact (local_size_fitted ap cost (fitJet_empty _ _ _ _) ((localFit Y ok).1.size ap)).trans
      (mul_le_mul_of_nonneg_right jl (sqrt_nonneg _))
  intro ν hv
  obtain ⟨hsize,cmp₁,cmp₂⟩ := (localFit Y ok).2 ν hv
  let V := budget n 0 ω Y
  have cs : |coeffAt ν (jetH q a) (jetG q a) Y| ≤ J*√V := by
    rw [←fitJet_law]
    exact (local_size_fitted ap cost (fitJet_empty _ _ _ _) (hsize.size ap)).trans
      (mul_le_mul_of_nonneg_right jl (sqrt_nonneg _))
  have vp : 0 < V := budget_pos le_rfl _ _
  have fp := fee_nn (M:=M) (K:=K) (T:=T) kp
  have zle := mul_le_mul_of_nonneg_left (rate_le Y ω) fp
  have zu : fee M K T κ*goalRate n p ≤ L*V :=
    zle.trans (mul_le_mul_of_nonneg_right fl vp.le)
  have su : HD44.Six.scale J 1*V + fee M K T κ*goalRate n p ≤ shifts M K T κ J 1*V := by
    rw [shifts,add_mul];exact add_le_add le_rfl zle
  obtain ⟨p₁,p₂,_,_⟩ := fit_width cst ac vp ok.2.2 cs rfl (shift_positive cst.jp _ _ _)
    (mul_nonneg fp goal_pos.le) zu su
  have reg := reg_of_limit mn cst.eta law.std rl ok.1
  exact ⟨cs,trial_of_integral mn cst.eta kp ku law fac loc lo rs reg hv p₁ ap room sn tiny hsize cmp₁,
    trial_of_integral mn cst.eta kp ku law fac loc lo rs reg hv p₂ ap room sn tiny hsize cmp₂⟩

end SparseRank
end Counts
end HD44.Six
