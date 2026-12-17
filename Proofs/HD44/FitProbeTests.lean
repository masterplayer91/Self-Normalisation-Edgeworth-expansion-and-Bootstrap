import HD44.JetBounds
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

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}

def shifts (M K T κ J Z : ℝ) := HD44.Six.scale J Z + fee M K T κ

def fittedApprox (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (q a t : ℝ) :=
  addJet (diagonal n (trim Y) q t) (fitJet Y q a (Wild45.raw ν 4))

def FitEstimate (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (q a t A T κ V : ℝ) :=
  Estimate (sample ν n) (runFlags Y q t) n F q A T κ V (columnCost Y)
    (fittedApprox ν Y q a t)

/-- These are ordinary intersection estimates at deterministic levels
conditional on the design. There is no input about a signed sum. -/
def FittedLocal (Y : Rows n p) (F : Mat p) (q a A T κ M K V J Z L : ℝ) :=
  let w := L*V
  let d := HD44.Six.scale J Z*V
  let z := fee M K T κ * goalRate n p
  JetBound n F q A V (columnCost Y) (fitJet Y q a 1) ∧
  ∀ ν, ν = W₁ ∨ ν = W₂ →
    let c := coeffAt ν (jetH q a) (jetG q a) Y
    JetBound n F q A V (columnCost Y) (fitJet Y q a (Wild45.raw ν 4)) ∧
    FitEstimate ν Y F q a (a-c-w+d+z) A T κ V ∧
    FitEstimate ν Y F q a (a-c+w-d-z) A T κ V

theorem fitted_one (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η t) (ap : 1 ≤ A)
    (room : fittedBase M T κ ≤ A/2)
    (size : JetBound n F q A V (columnCost Y) (fitJet Y q a (Wild45.raw ν 4)))
    (cmp : FitEstimate ν Y F q a t A T κ V)
    (err : |t + coeffAt ν (jetH q a) (jetG q a) Y - u| ≤ S*V) :
    TestAt ν Y F q A T κ V t u S := by
  have cl := close_trimmed (regime mn kp (lt_min_iff.mp rs).1).small design mn
    (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨unit,sum,maj⟩ := cut_diagonal mn ep kp ku law fac loc lo rs cl pa
  have fn : 0 ≤ fittedBase M T κ :=
    mul_nonneg (add_nonneg zero_le_one (block_price_nn kp)) base_nn
  apply combine (f:=diagonal n (trim Y) q t) ap fn room unit (fitJet_empty _ _ _ _) maj size cmp
  rw [fitJet_law,show tally n (diagonal n (trim Y) q t) = t from sum]
  exact err

theorem fit_width {z : ℝ} (cst : Constants η J Z L δ) (ac : a ∈ Set.Icc η (1-η))
    (vp : 0 < V) (sm : V < δ) (cs : |c| ≤ J*√V)
    (scale_eq : d = HD44.Six.scale J Z*V) (dn : 0 ≤ d) (zn : 0 ≤ z) (zu : z ≤ L*V) (r : d + z ≤ S*V) :
    padded η (a-c-L*V+d+z) ∧ padded η (a-c+L*V-d-z) ∧
    |a-c-L*V+d+z+c-(a-L*V)| ≤ S*V ∧ |a-c+L*V-d-z+c-(a+L*V)| ≤ S*V := by
  have t := (width cst vp sm cs).1
  have s := mul_pos cst.lp vp
  have cut : |c| + 9*(L*V) + d ≤ η/2 := by rw [scale_eq];exact t
  obtain ⟨cl,cu⟩ := abs_le.mp (le_refl |c|)
  refine ⟨central_shift ac (abs_le.mpr ⟨?_,?_⟩),central_shift ac (abs_le.mpr ⟨?_,?_⟩),
    abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [dn,zn,zu,s,cut,cl,cu,r]

def makeRun (cst : Constants η J Z L δ) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η)) (ap : 1 ≤ A) (room : fittedBase M T κ ≤ A/2)
    (dom : dominates ω) (cost : ∀ j, expenses F q A j ≤ ω.w j)
    (jl : 2*C+1 ≤ J) (fl : fee M K T κ ≤ L)
    (localFit : ∀ Y : Rows n p, good P M Z δ ω Y →
      FittedLocal Y F q a A T κ M K (budget n 0 ω Y) J Z L) :
    RunData P n F q η a M κ K T C A J Z L δ (shifts M K T κ J Z) where
  ω := ω
  dom := dom
  cost := cost
  h := jetH q a
  g := jetG q a
  meas := jetH_meas _ _
  size Y ok := by
    rw [←fitJet_true]
    exact (local_size_fitted ap cost (fitJet_empty _ _ _ _) ((localFit Y ok).1.size ap)).trans
      (mul_le_mul_of_nonneg_right jl (sqrt_nonneg _))
  fitted Y ok ν hv := by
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
    have su : HD44.Six.scale J Z*V + fee M K T κ*goalRate n p ≤ shifts M K T κ J Z*V := by
      rw [shifts,add_mul];exact add_le_add le_rfl zle
    obtain ⟨p₁,p₂,e₁,e₂⟩ := fit_width cst ac vp ok.2.2 cs rfl (shift_positive cst.jp _ _ _)
      (mul_nonneg fp goal_pos.le) zu su
    exact ⟨cs,fitted_one mn cst.eta kp ku law fac loc lo rs ok.1 p₁ ap room hsize cmp₁ e₁,
      fitted_one mn cst.eta kp ku law fac loc lo rs ok.1 p₂ ap room hsize cmp₂ e₂⟩

end SparseRank
end Counts
end HD44.Six
