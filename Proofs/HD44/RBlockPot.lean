import HD44.RBlockLaplace
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
namespace Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
open scoped Classical
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T b r a : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y D : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}
variable {I : Finset (Fin p)} {x₀ : Arr p} {F : Mat p} {ρ K H : ℝ}
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {f g : V → ℝ}
variable {S₀ : Set (Vec n)} {E : V → Arr n}
open Tilt.Jet (Controlled)
variable {U : Fin p → Vec n} {c l : ℝ}
open Tilt.Jet (momentCost momentCost_one jet_near)

def integralPrice (c b l A : ℝ) := (64*A)^6 * (exp 1 * momentCost c b l)

theorem integralPrice_one (c b l : ℝ) (ap : 1 ≤ A) : 1 ≤ integralPrice c b l A :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (momentCost_one ..))

theorem potential_cost (ms : MeasurableSet S₀) (sm : ContDiffAt ℝ ∞ E x) (ez : E x = 0)
    (cp : 0 < c) (cq : c ≤ q) (ne : I.Nonempty) (bn : 0 ≤ b) (ln : 0 ≤ l)
    (base : exp (-(l*I.card)*(1+q^2)) ≤ (freq n).real S₀)
    (size : ∀ i ∈ I,dot (U i) (U i) ≤ b/q^2) (ap : 1 ≤ A) (len : vs.length ≤ 4)
    (bd : ∀ z : Vec n,∀ us : List V,us.Sublist vs →
      |jet us (fun u => Laplace.lin feature z (E u)) x| ≤ A^I.card * envelopeRoot I U z ^ 2) :
    |jet vs (fun y => pot S₀ (E y)) x| ≤ integralPrice c b l A ^ I.card * (freq n).real S₀ := by
  rw [potential_exchange ms sm ez vs,←Real.norm_eq_abs]
  obtain ⟨hi,up⟩ := envelope_sum cp cq ne bn ln base size
  have an := zero_le_one.trans ap
  refine (norm_integral_le_of_norm_le (hi.const_mul (((64*A)^6)^I.card)) ?_).trans ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs]
    exact density_pointwise sm ez ne ap len z (bd z)
  · rw [integral_const_mul,integralPrice,mul_pow _ _ I.card,mul_assoc]
    exact mul_le_mul_of_nonneg_left up (by positivity)

def ratioPrice (c b l A : ℝ) := (64*integralPrice c b l A)^5

theorem ratioPrice_one (c b l : ℝ) (ap : 1 ≤ A) : 1 ≤ ratioPrice c b l A :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (integralPrice_one c b l ap))

theorem ratio_cost (ms : MeasurableSet S₀) (sm : ContDiffAt ℝ ∞ E x) (ez : E x = 0)
    (cp : 0 < c) (cq : c ≤ q) (ne : I.Nonempty) (bn : 0 ≤ b) (ln : 0 ≤ l)
    (base : exp (-(l*I.card)*(1+q^2)) ≤ (freq n).real S₀)
    (size : ∀ i ∈ I,dot (U i) (U i) ≤ b/q^2) (ap : 1 ≤ A) (len : vs.length ≤ 4)
    (bd : ∀ z : Vec n,∀ us : List V,us.Sublist vs →
      |jet us (fun u => Laplace.lin feature z (E u)) x| ≤ A^I.card * envelopeRoot I U z ^ 2) :
    |jet vs (fun y => pot S₀ (E y) / pot Set.univ (E y)) x| ≤
      ratioPrice c b l A ^ I.card * (freq n).real S₀ := by
  have s (S : Set (Vec n)) (hs : MeasurableSet S) :
      ContDiffAt ℝ ∞ (fun y => pot S (E y)) x := by
    exact ContDiffAt.comp (g:=pot S) x (by rw [ez];exact pot_smooth hs) sm
  have j := integralPrice_one c b l ap
  have base' := base.trans (measureReal_mono (Set.subset_univ _))
  refine (quotient_jets (H:=(freq n).real S₀) (s S₀ ms) (s _ MeasurableSet.univ) (by rw [ez,pot_zero])
    (one_le_pow₀ j (n:=I.card)) measureReal_nonneg len ?_ ?_).trans ?_
  · intro us hu
    exact potential_cost ms sm ez cp cq ne bn ln base size ap (hu.length_le.trans len)
      (fun z _ hw => bd z _ (hw.trans hu))
  · intro us hu
    simpa using potential_cost MeasurableSet.univ sm ez cp cq ne bn ln base' size ap
      (hu.length_le.trans len) (fun z _ hw => bd z _ (hw.trans hu))
  · apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    rw [ratioPrice,←pow_mul,Nat.mul_comm,pow_mul,mul_pow _ _ I.card]
    have w := pow_nonneg (zero_le_one.trans j) I.card
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 64)
        (card_pos.mpr ne).ne') w) _

end Counts.SparseRank.TrialPoly
end HD44.Six
