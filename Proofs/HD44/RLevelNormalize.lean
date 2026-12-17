import HD44.RLevelRadius
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {j : Fin p}
variable {c q s u C N : ℝ} {L : Fin k → Fin p → Params p}


def levelPrice (c C : ℝ) := 1 + |C| * Level.factor c C 6 + 4^6*(Level.factor c C 6/c^2)

theorem levelPrice_nonneg (c C : ℝ) : 0 ≤ levelPrice c C := by
  have h := Level.factor_nn c C 6
  unfold levelPrice
  positivity

namespace Level
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop} {U V : ℝ}

theorem normalized (cp : 0 < c) (cq : c ≤ q) (cn : 1 ≤ C)
    (l r a : E →L[ℝ] ℝ) (lz : l z = 0) (rz : r z = 0) (az : |a z| ≤ C*q)
    (bd : ∀ x,P x → |l x| ≤ 2*C/q ∧ |r x| ≤ 2*C/q)
    (av : ∀ x,P x → |a x| ≤ 1/q)
    (ne : vs ≠ []) (good : ∀ x ∈ vs,P x)
    (len : vs.length ≤ 6) : |jet vs (⇑a * rad l r) z| ≤ levelPrice c C / q := by
  have qp := cp.trans_le cq
  have cn' := zero_lt_one.trans_le cn
  let B := factor c C 6
  have bn : 0 ≤ B := factor_nn c C 6
  have pr := prod_residual a.contDiff.contDiffAt (radius l r z).1
    (by positivity : 0 ≤ 1/q) (by positivity : 0 ≤ B/q^2) ne good
    (fun _ h _ g => linear a (by positivity) h g av)
    (fun _ h hl g => rad_bound cp cq cn l r lz rz bd h g (hl.le.trans len) le_rfl)
  rw [rad_one l r lz rz,mul_one] at pr
  have e := mul_le_mul (show (4:ℝ)^vs.length ≤ 4^6 from pow_le_pow_right₀ (by norm_num) len)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left bn (by positivity : 0 < c^2)
      (pow_le_pow_left₀ cp.le cq 2)) (by positivity : 0 ≤ 1/q))
    (by positivity) (by norm_num)
  have x := linear (z:=z) a (by positivity : 0 ≤ 1/q) ne good av
  have y : |a z * jet vs (rad l r) z| ≤ C*q * (B/q^2) := by
    rw [abs_mul]
    exact mul_le_mul az (rad_bound cp cq cn l r lz rz bd ne good len le_rfl)
      (abs_nonneg _) (by positivity)
  have w := pr.trans e
  refine le_trans ?_ (show 1/q + C*q * (B/q^2) + 4^6 * (1/q * (B/c^2)) = levelPrice c C / q by
      unfold levelPrice B
      rw [abs_of_pos cn']
      field_simp
      ring).le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp x).1,(abs_le.mp y).1,(abs_le.mp w).1],
    by linarith only [(abs_le.mp x).2,(abs_le.mp y).2,(abs_le.mp w).2]⟩

theorem times_const (hf : ContDiffAt ℝ ∞ f z) (b : ℝ) (vs : List E) :
    jet vs (fun x => b*f x) z = b*jet vs f z := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    have h : along v (fun x => b*f x) =ᶠ[𝓝 z] fun x => b*along v f x := by
      filter_upwards [diff_near hf] with x d
      unfold along
      rw [(d.hasFDerivAt.const_mul b).fderiv]
      rfl
    rw [jet,jet_near h,ih (smooth_along hf v),jet]

end Level

end HD44.Six.Counts.SparseRank.Tilt.Jet
