import HD44.RScoreBound
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Winner (dot freq likelihood translated_mass)
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)}
variable {l t q η T α M κ K c b B C A H : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V}
variable {θ : V → Directions m} {z : Space m} {S : Set (Vec m)}

def mult (A : ℝ) := 64*(3+288*A)

theorem exp_bound (sm : ContDiffAt ℝ ∞ θ x) (hz : θ x=0)
    (cost : rowsSmall θ x vs A) (len : vs.length ≤ 6) (an : 0 ≤ A) (z : Space m) :
    |jet vs (fun y => exp (logLike θ z y)) x| ≤ (mult A)^6 * major θ x vs z := by
  let h := root θ x vs z
  have ho : 1 ≤ h := unit_root θ x vs z
  have hn := zero_le_one.trans ho
  have hl : logLike θ z x = 0 := by simp [logLike,hz]
  have g : ∀ us : List V, us.Sublist vs → |jet us (logLike θ z) x| ≤ (3+288*A)*h^2 := by
    intro us hu
    exact log_bound sm (fun ws hw => cost ws (hw.trans hu)) (hu.length_le.trans len) an hn
      (fun i => (under_root θ x z hu i).1) (fun i => (under_root θ x z hu i).2)
  have ap : 1 ≤ (3+288*A)*h^2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ho)
  refine (jexp (smooth_log sm z) hl ap g len).trans ((pow_le_pow_right₀
    (by linarith : 1 ≤ 64*((3+288*A)*h^2)) len).trans_eq ?_)
  rw [← mul_assoc,mul_pow,←pow_mul]
  exact congrArg (fun r => mult A ^ 6 * r) (root_eq θ x vs z)

def ctrl (c B : ℝ) := (mult (B/c^2) * exp 1)^6

theorem ctrl_one (c : ℝ) (bn : 0 ≤ B) : 1 ≤ ctrl c B :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by unfold mult; linarith [show 0 ≤ B/c^2 by positivity]) (Real.one_le_exp (by norm_num)))

theorem absorb (cp : 0 < c) (cq : c ≤ q) (kp : 1 ≤ k) (bn : 0 ≤ B) :
    mult (B*k/q^2) ^ 6 ≤ ctrl c B ^ k := by
  have u : (1:ℝ) ≤ k := by exact_mod_cast kp
  have d : B*k/q^2 ≤ B/c^2*k := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ cp.le cq 2)
  have ho : 1 ≤ mult (B/c^2) := by unfold mult; linarith [show 0 ≤ B/c^2 by positivity]
  have bk : mult (B*k/q^2) ≤ (mult (B/c^2)*exp 1)^k := by
    rw [mul_pow,←Real.exp_nat_mul,mul_one]
    refine le_trans (b := mult (B/c^2)*k) ?_
      (mul_le_mul (le_self_pow₀ ho (by omega)) (by linarith [Real.add_one_le_exp k])
        (by positivity) (by exact pow_nonneg (zero_le_one.trans ho) _))
    unfold mult
    linarith
  unfold ctrl
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by unfold mult; positivity) bk _

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
