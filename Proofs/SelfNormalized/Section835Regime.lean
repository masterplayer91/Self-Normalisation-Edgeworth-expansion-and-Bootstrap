import SelfNormalized.Section835Columns
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

def sampleGate (A B H δ : ℝ) :=
  min 1 (min (1/(H^4+1)) (exp (-(A^2*(2*energyConst B)/δ^4))))

theorem gate_pos : 0 < sampleGate A B H δ := by unfold sampleGate;positivity

theorem raw_gate [NeZero n] (dn : 1 ≤ D) (nd : log (n:ℝ) ≤ D)
    (dp : 0 < δ) (small : D^3/n ≤ sampleGate A B H δ) :
    let r := D^3/(n:ℝ)^2
    n*r ≤ 1 ∧ r*H^4 ≤ 1 ∧ A^2*(2*energyConst B) ≤ δ^4*D := by
  intro r
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have dn' := zero_lt_one.trans_le dn
  have nr : n*r = D^3/n := by unfold r;field_simp;ring
  obtain ⟨a,b,c⟩ := show D^3/n ≤ 1 ∧ D^3/n ≤ 1/(H^4+1) ∧
      D^3/n ≤ exp (-(A^2*(2*energyConst B)/δ^4)) from by
    simpa only [sampleGate,le_min_iff] using small
  refine ⟨nr.le.trans a,?_,?_⟩
  · have rn : 0 ≤ r := by unfold r;positivity
    have s := (le_mul_of_one_le_left rn no).trans (nr.le.trans b)
    have k := (le_div_iff₀ (by positivity : 0 < H^4+1)).mp s
    linarith only [k,rn]
  · have u : 1/(n:ℝ) ≤ exp (-(A^2*(2*energyConst B)/δ^4)) :=
      le_trans (div_le_div_of_nonneg_right (one_le_pow₀ dn) np.le) c
    have v := log_le_log (by positivity) u
    rw [log_div (by norm_num) np.ne',log_one,zero_sub,log_exp,neg_le_neg_iff] at v
    rw [mul_comm (δ^4)]
    exact (div_le_iff₀ (by positivity : 0 < δ^4)).mp (v.trans nd)
#print axioms raw_gate
end OrdinaryWildThreeHalves.Calibration.Endpoints
