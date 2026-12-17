import HD44.RBlockMoment
import HD44.RBlockQuot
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

open Tilt.Jet (jet_near)
variable {U : Fin p → Vec n} {c l : ℝ}

theorem potential_exchange (ms : MeasurableSet S₀) (sm : ContDiffAt ℝ ∞ E x) (ez : E x = 0)
    (vs : List V) :
    jet vs (fun y => pot S₀ (E y)) x =
      ∫ z in S₀,jet vs (fun y => exp (Laplace.lin feature z (E y))) x ∂freq n := by
  let w := S₀.indicator (1 : Vec n → ℝ)
  have mw : Measurable w := measurable_const.indicator ms
  have hw : ∀ z, |w z| ≤ dot z z ^ (0:ℕ) := by
    intro z
    by_cases h : z ∈ S₀ <;> simp [w,h]
  have ht : E x ∈ Laplace.domain (Coord n) := by simp [ez,Laplace.domain]
  have a := (Tilt.Jet.Exchange.exchange (envelope n) mw hw sm ht
    (contDiffAt_const (c:=(1:ℝ))) vs).2
  rw [← integral_indicator ms]
  have id : (S₀.indicator (fun z => jet vs (fun y => exp (Laplace.lin feature z (E y))) x)) =
      fun z => w z * jet vs (fun y => exp (Laplace.lin feature z (E y))) x := by
    funext z
    by_cases h : z ∈ S₀ <;> simp [w,h]
  rw [id]
  unfold Tilt.Jet.Exchange.term Tilt.Jet.Exchange.weighted Tilt.Jet.Exchange.integrand at a
  simpa only [pot,one_mul] using a

theorem density_pointwise (sm : ContDiffAt ℝ ∞ E x) (ez : E x = 0)
    (ne : I.Nonempty) (ap : 1 ≤ A) (len : vs.length ≤ 4) (z : Vec n)
    (bd : ∀ us : List V,us.Sublist vs →
      |jet us (fun u => Laplace.lin feature z (E u)) x| ≤ A^I.card * envelopeRoot I U z ^ 2) :
    |jet vs (fun y => exp (Laplace.lin feature z (E y))) x| ≤
      ((64*A)^6)^I.card * envelopeSum I U z := by
  obtain ⟨one,_,eq⟩ := envelope_root I U z
  have h : 1 ≤ A^I.card * envelopeRoot I U z ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ap) (one_le_pow₀ one)
  have s : ContDiffAt ℝ ∞ (fun u => Laplace.lin feature z (E u)) x :=
    (Laplace.lin feature z).contDiff.comp_contDiffAt _ sm
  have kn := card_pos.mpr ne
  have a := Tilt.Jet.Score.jexp s (by simp [ez]) h bd (by omega)
  refine a.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ 64*(A^I.card * envelopeRoot I U z ^2))
    (by omega : vs.length ≤ 6)).trans ?_)
  rw [←mul_assoc,mul_pow,←pow_mul (envelopeRoot I U z),show (2:ℕ)*6=12 by decide,eq]
  refine mul_le_mul_of_nonneg_right ?_ (by rw [←eq];positivity)
  rw [←pow_mul,Nat.mul_comm,pow_mul,mul_pow _ _ I.card]
  have an := zero_le_one.trans ap
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 64) (by omega))
      (by positivity)) _

end Counts.SparseRank.TrialPoly
end HD44.Six
