import HD44.ShiftedEvent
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

/-- Bound for arbitrary coordinate thresholds, including very large
thresholds. The reference mass is that of the unperturbed intersection. -/
theorem moved_jets (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ne : I.Nonempty) (σ : I → Bool)
    (sg : ∀ j,(I.card:ℝ)*(Dsize n p)^2*dot (G j-F j) (G j-F j) ≤ H)
    (ev : Above E G I σ (q-s/√(Dsize n p))) (me : MeasurableSet E)
    (bn : 0 ≤ B) (safe : Safe B us) (len : us.length = m) :
    |mixed (translate E) us 0| ≤ 11 * charge m T κ B * √(Dsize n p)^m *
      (exp 1 * shiftBase T κ H s)^I.card * joint (table F q) I := by
  let U := E ∪ orthant F q I (signVec I σ)
  let v := (I.card:ℝ)*Dsize n p
  have ci : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have vn : 1 ≤ v := one_le_mul_of_one_le_of_one_le ci size_lb
  have u := (mass_lower law.std law.spec kp fac loc _ (signVec_abs I σ)).trans
    (measureReal_mono (μ:=freq p) (show orthant F q I (signVec I σ) ⊆ U from Set.subset_union_right))
  have cn := massCost_nn (zero_le_one.trans loc.Ap) kp.le
  have m0 : exp (-(massCost T κ * (√v)^2))/4 ≤ (freq p).real U := by
    rw [sq_sqrt (zero_le_one.trans vn)];exact u
  have h := mixed_sub_estimate (show E ⊆ U from Set.subset_union_left) me safe
    (one_le_sqrt.mpr vn) cn m0
  rw [len] at h
  have uc : (freq p).real U ≤ 11 * (shiftBase T κ H s)^I.card * joint (table F q) I := by
    refine (measureReal_union_le _ _).trans ((add_le_add (moved_event kp law fac loc ne σ sg ev)
      (orthant_le F q I σ)).trans ?_)
    have y := one_le_pow₀ (shiftBase_one (zero_le_one.trans loc.Ap) kp H s) (n:=I.card)
    nlinarith only [mul_le_mul_of_nonneg_right y (joint_nn (table_nn F q) I)]
  have z := cost_nn bn m (massCost T κ)
  have dt := power_charge m ne (zero_le_one.trans (size_lb (n:=n) (p:=p)))
  have ge : weightJet B m * boundJet m (√v) (massCost T κ) B =
      mixedCost m (massCost T κ) B * √v^m := by unfold boundJet mixedCost;ring
  rw [ge] at h
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left dt z) uc measureReal_nonneg
    (by positivity)).trans_eq ?_)
  unfold charge;rw [mul_pow (exp 1) (shiftBase _ _ _ _)];ring

/-- The covariance part of the estimate applies to every positive
semidefinite matrix with perturbation supported on the selected block. -/
theorem covariance_jets (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ne : I.Nonempty)
    (ps : Q.PosSemidef) (cl : CloseBlock P Q I (Dsize n p) R) :
    ∃ G : Mat p, G*G.transpose = Q ∧
    ∀ (σ : I → Bool) (s : ℝ) (E : Set (Vec p)) (B : ℝ) (us : List (Vec p)),
      Above E G I σ (q-s/√(Dsize n p)) → MeasurableSet E → 0 ≤ B → Safe B us →
      |mixed (translate E) us 0| ≤ 11 * charge us.length T κ B * √(Dsize n p)^us.length *
        (exp 1 * shiftBase T κ (R^2/κ) s)^I.card * joint (table F q) I := by
  obtain ⟨G,gq,sg⟩ := close_factor kp law fac ps cl
  exact ⟨G,gq,fun σ _ _ _ _ ev me bn h => moved_jets kp law fac loc ne σ sg ev me bn h rfl⟩

end Counts
end HD44.Six
