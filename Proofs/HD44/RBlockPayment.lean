import HD44.RBlockCostsObservedDef
import HD44.RScoreBills
import HD44.ObsPolyRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open TrialPoly (frame horizontal pulse costPrice costPrice_one)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {D : Rows p p}
variable {q t M κ K η b ρ T A B C a H : ℝ} {F : Counts.Mat p} {W : Weights p C}
variable {x₀ : Slot p → ℝ} {I : Finset (Fin p)}

/-- The same comparison covers the marked and the unmarked sums. -/
theorem obs_payment_general (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Central n D q η T t)
    (bn : 0 ≤ B) {J : Fin p → ℝ} (pn : ∀ i, 0 ≤ J i)
    (dual : ∑ i, incidenceCost F q (B*fittedBase M T κ) i * J i ≤ 1) :
    (∑ k ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard k,
      obsCharge n D q t B J I) ≤ Counts.price K T (B*fittedBase M T κ)+1 := by
  have fn := zero_le_one.trans (fittedBase_one kp (zero_le_one.trans loc.Ap) M)
  refine le_trans ?_ (Tilt.Jet.face_sum ku law fac loc (mul_nonneg bn fn) pn dual)
  refine sum_le_sum fun k hk => sum_le_sum fun I hi => ?_
  have lim := (mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))
  have ch := diagonal_of_chart mn kp law fac loc reg cl h I lim
  unfold obsCharge Tilt.Jet.face
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (sum_nonneg fun i _ => pn i))
  refine (mul_le_mul_of_nonneg_left ch (pow_nonneg bn _)).trans_eq ?_
  simp only [cover,mul_pow,mul_assoc]

theorem obs_payment (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Central n D q η T t)
    (bn : 0 ≤ B) (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A)
    (we : W.w = Counts.SparseRank.invoice F q A) (r : Fin p) (ha : 0 ≤ a)
    (hw : a * W.w r ≤ 1) :
    (∑ k ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard k,
      obsCharge n D q t B (pulse r a) I) ≤ Counts.price K T (B*fittedBase M T κ)+1 := by
  have fn := zero_le_one.trans (fittedBase_one kp (zero_le_one.trans loc.Ap) M)
  refine obs_payment_general mn kp ku law fac loc reg cl h bn ?_ ?_
  · intro i
    unfold pulse
    split <;> simp [ha]
  · simpa [pulse,mul_comm] using
      (mul_le_mul_of_nonneg_left (invoice_incidence (mul_nonneg bn fn) ap ba we r) ha).trans hw

theorem obs_payment_zero (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Central n D q η T t) (bn : 0 ≤ B) :
    (∑ k ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard k,
      obsCharge n D q t B (fun _ => 0) I) ≤ Counts.price K T (B*fittedBase M T κ)+1 :=
  obs_payment_general mn kp ku law fac loc reg cl h bn (fun _ => le_rfl) (by simp)

end HD44.Six.Osc.Cubic.Observed
