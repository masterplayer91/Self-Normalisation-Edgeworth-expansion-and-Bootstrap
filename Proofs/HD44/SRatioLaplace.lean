import HD44.SRatioMoment
import HD44.SRatioQuot
import HD44.RInterJet
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open Counts Counts.SparseRank
open Winner (dot freq)
open Steps
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {p n m k : ℕ} [NeZero n] [NeZero m] {I : Finset (Fin p)} {b l c B H A L q : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V} {S₀ : Set (Vec n)} {U : Fin p → Vec n}

variable {ι : Type} [Fintype ι] {X : ι → Vec n → ℝ} {W : Vec n → ℝ}
variable {E : V → ι → ℝ}

def gaussianPot (X : ι → Vec n → ℝ) (S : Set (Vec n)) :=
  Laplace.transform (freq n) X (S.indicator 1)

theorem gaussianPot_zero (X : ι → Vec n → ℝ) : gaussianPot X Set.univ 0 = 1 := by
  simp [gaussianPot,Laplace.transform,Laplace.val]

theorem gaussianPot_smooth (env : Laplace.Envelope (freq n) X W) (ms : MeasurableSet S₀) :
    ContDiffAt ℝ ∞ (gaussianPot X S₀) 0 := by
  have hm : Measurable (S₀.indicator (1 : Vec n → ℝ)) := measurable_const.indicator ms
  apply env.smooth (k := 0) hm
  · intro z
    by_cases hz : z ∈ S₀ <;> simp [hz]
  · simp [Laplace.domain]

theorem potential_exchange (env : Laplace.Envelope (freq n) X W) (ms : MeasurableSet S₀) (sm : ContDiffAt ℝ ∞ E x) (ez : E x = 0)
    (vs : List V) :
    jet vs (fun y => gaussianPot X S₀ (E y)) x =
      ∫ z in S₀,jet vs (fun y => exp (Laplace.lin X z (E y))) x ∂freq n := by
  let w := S₀.indicator (1 : Vec n → ℝ)
  have mw : Measurable w := measurable_const.indicator ms
  have hw : ∀ z, |w z| ≤ W z ^ (0:ℕ) := by
    intro z
    by_cases h : z ∈ S₀ <;> simp [w,h]
  have ht : E x ∈ Laplace.domain ι := by simp [ez,Laplace.domain]
  have a := (Tilt.Jet.Exchange.exchange env mw hw sm ht
    (contDiffAt_const (c:=(1:ℝ))) vs).2
  rw [← integral_indicator ms]
  have id : (S₀.indicator (fun z => jet vs (fun y => exp (Laplace.lin X z (E y))) x)) =
      fun z => w z * jet vs (fun y => exp (Laplace.lin X z (E y))) x := by
    funext z
    by_cases h : z ∈ S₀ <;> simp [w,h]
  rw [id]
  unfold Tilt.Jet.Exchange.term Tilt.Jet.Exchange.weighted Tilt.Jet.Exchange.integrand at a
  simpa only [gaussianPot,one_mul] using a

theorem density_pointwise (sm : ContDiffAt ℝ ∞ E x) (ez : E x = 0)
    (ne : I.Nonempty) (ap : 1 ≤ A) (len : vs.length ≤ 10) (z : Vec n)
    (bd : ∀ us : List V,us.Sublist vs →
      |jet us (fun u => Laplace.lin X z (E u)) x| ≤ A^I.card * envelopeRoot I U z ^ 2) :
    |jet vs (fun y => exp (Laplace.lin X z (E y))) x| ≤
      ((1024*A)^10)^I.card * envelopeSum I U z := by
  obtain ⟨one,_,eq⟩ := envelope_root I U z
  have h : 1 ≤ A^I.card * envelopeRoot I U z ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ap) (one_le_pow₀ one)
  have s : ContDiffAt ℝ ∞ (fun u => Laplace.lin X z (E u)) x :=
    (Laplace.lin X z).contDiff.comp_contDiffAt _ sm
  have kn := card_pos.mpr ne
  have a := jexp10 s (by simp [ez]) h bd (by omega)
  refine a.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ 1024*(A^I.card * envelopeRoot I U z ^2))
    (by omega : vs.length ≤ 10)).trans ?_)
  rw [←mul_assoc,mul_pow,←pow_mul (envelopeRoot I U z),show (2:ℕ)*10=20 by decide,eq]
  refine mul_le_mul_of_nonneg_right ?_ (by rw [←eq];positivity)
  rw [←pow_mul,Nat.mul_comm,pow_mul,mul_pow _ _ I.card]
  have an := zero_le_one.trans ap
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 1024) (by omega))
      (by positivity)) _


end HD44.Six.Osc.Cubic.Observed.Canon
