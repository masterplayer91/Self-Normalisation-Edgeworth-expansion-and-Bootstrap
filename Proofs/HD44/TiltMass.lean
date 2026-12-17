import HD44.TiltPolynomial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

variable {S : Set (Vec m)} {θ : Directions m}

def mask (S : Set (Vec m)) (z : Space m) : ℝ := S.indicator 1 z.2.2
def moved (S : Set (Vec m)) (θ : Directions m) : Set (Space m) :=
  {z | shift θ z + z.2.2 ∈ S}
def mass (S : Set (Vec m)) (θ : Directions m) := (law m).real (moved S θ)

lemma meas_mask (hs : MeasurableSet S) : Measurable (mask S) :=
  (measurable_const.indicator hs).comp measurable_snd.snd

lemma mask_le (S : Set (Vec m)) (z : Space m) : |mask S z| ≤ energy z ^ 0 := by
  by_cases h : z.2.2 ∈ S <;> simp [mask,h]

lemma meas_moved (hs : MeasurableSet S) (θ : Directions m) : MeasurableSet (moved S θ) := by
  have ms : Measurable (shift θ) := by
    apply measurable_pi_lambda
    intro i
    simp only [shift_eval]
    fun_prop
  exact hs.preimage (ms.add measurable_snd.snd)

lemma triple {f : Space m → ℝ} (hf : Integrable f (law m)) :
    (∫ z, f z ∂law m) = ∫ a, ∫ b, ∫ z, f (a,b,z) ∂freq m ∂N ∂N := by
  rw [integral_prod _ hf]
  apply integral_congr_ae
  exact hf.prod_right_ae.mono fun a ha => integral_prod _ ha

lemma repr (hs : MeasurableSet S) (ht : coef θ ∈ Laplace.domain (Terms m)) :
    mass S θ = Laplace.transform (law m) feature (mask S) (coef θ) := by
  unfold mass Laplace.transform
  have mi := meas_moved hs θ
  have int : Integrable ((moved S θ).indicator (1 : Space m → ℝ)) (law m) :=
    (integrable_const (1 : ℝ)).indicator mi
  rw [← integral_indicator_one mi, triple int,
    triple ((envelope m).intval (meas_mask hs) (mask_le S) ht)]
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun b => ?_
  let v := shift θ (a,b,0)
  have e (z : Vec m) : shift θ (a,b,z) = v := by
    funext j
    simp only [v,shift_eval]
  have eq : (fun z : Vec m => (moved S θ).indicator (1 : Space m → ℝ) (a,b,z)) =
      {z | v + z ∈ S}.indicator (1 : Vec m → ℝ) := by
    funext z
    simp only [Set.indicator, moved, Set.mem_setOf_eq, e, Pi.one_apply]
  have hm : MeasurableSet {z | v + z ∈ S} := hs.preimage (measurable_const.add measurable_id)
  dsimp only
  rw [eq, integral_indicator_one hm, translated_mass v S hs, ← integral_indicator hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ S <;> simp [Laplace.val, exponent, mask, hz, e, likelihood]

theorem smooth_mass (hs : MeasurableSet S) : ContDiffAt ℝ ∞ (mass S) 0 := by
  have ht : coef (0 : Directions m) ∈ Laplace.domain (Terms m) := by
    simp [Laplace.domain]
  have cm := (smooth_coef m).contDiffAt (x := 0)
  refine (((envelope m).smooth (meas_mask hs) (mask_le S) ht).comp 0 cm).congr_of_eventuallyEq ?_
  filter_upwards [cm.continuousAt.eventually ((Laplace.domain_open _).eventually_mem ht)] with θ h
  exact repr hs h

end Tilt

end HD44.Six.Counts.SparseRank
