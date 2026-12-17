import SelfNormalized.Section839IntPopCoefficient
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

open EvenFit.One.Trilinear (Cubic monomial coeff unit)
variable {Y:Vec p→ℝ} {L q:ℝ}
namespace Response
variable [NeZero p]

/-- Order-three and order-two terms retain the same padded Gaussian mass
used in the intersection summation. -/
theorem Central.tensor_score (h:Central P F M κ K η q s)
    (mn:0≤M) (J:Finset (Fin p)):
    |contract (mom3 P) (rowTerm P F s J)| ≤
      (1+2*M) * (price κ q 3 * cover (padded F s) weight J) := by
  let r:=1+2*M
  have rp:0<r:=by unfold r;positivity
  let σ:=fun i j k=>mom3 P i j k/r
  have hσ(i j k):|σ i j k|≤1:=by
    unfold σ
    rw [abs_div,abs_of_pos rp,div_le_one rp]
    exact mom3_le h.law i j k
  have scale:contract (mom3 P) (rowTerm P F s J)=r*contract σ (rowTerm P F s J):=by
    rw [contract_apply,contract_apply]
    simp only [mul_sum]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun k _=>?_
    unfold σ
    field_simp
  rw [scale,abs_mul,abs_of_pos rp]
  apply mul_le_mul_of_nonneg_left _ rp.le
  by_cases j:J=∅
  · have e : rowTerm P F s J = 0 := by funext u;simp [rowTerm,j]
    rw [e,map_zero,abs_zero]
    exact mul_nonneg (price_nn h.kp h.hq _) (cover_nn (padded_nn _ _) wpos _)
  · have w:=window h.law h.kp h.up h.fac h.hq h.sq h.lg J
    unfold rowTerm
    simp only [if_neg j]
    exact w.triple σ hσ (coreIndex J) rfl

theorem Central.leg_score (h:Central P F M κ K η q s)
    (sc:HasScore (P:Measure (Vec p)) Y L) (ln:0≤L) (J:Finset (Fin p)):
    |linLayer P F s J (crossScore P Y)| ≤
      (1+L) * (price κ q 2 * cover (padded F s) weight J) := by
  let r:=1+L
  have rp:0<r:=by unfold r;positivity
  let v:=fun i=>crossScore P Y i/r
  have hv(i):|v i|≤1:=by
    unfold v
    rw [abs_div,abs_of_pos rp,div_le_one rp]
    exact (score_cross h.law sc i).2
  have scale:linLayer P F s J (crossScore P Y)=r*linLayer P F s J v:=by
    rw [leg_expand J (crossScore P Y),leg_expand J v,mul_sum]
    apply sum_congr rfl;intro i _
    unfold v
    field_simp
  rw [scale,abs_mul,abs_of_pos rp]
  apply mul_le_mul_of_nonneg_left _ rp.le
  have w:=window h.law h.kp h.up h.fac h.hq h.sq h.lg J
  refine (w.leg_abs (fun i=>v (coreIndex J i)) (fun i=>hv _)).trans
    (le_trans (le_add_of_nonneg_right ?_) (double_price h.kp h.hq w.hp J.card))
  have:=w.hp
  positivity

theorem Central.correction_estimate (h:Central P F M κ K η q s) (n:ℕ)
    (mn:0≤M) (sc:HasScore (P:Measure (Vec p)) Y L) (ln:0≤L) (J:Finset (Fin p)):
    |movedCorrection n P F s g Y J| ≤
      (((1+2*M) * price κ q 3 + |g| * (1+L) * price κ q 2)/√n) *
      cover (padded F s) weight J := by
  unfold movedCorrection
  rw [movedTerm_formula h.law sc J,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  refine (div_le_div_of_nonneg_right ((abs_add_le ..).trans
    (add_le_add (h.tensor_score mn J) ((abs_mul g _).le.trans
      (mul_le_mul_of_nonneg_left (h.leg_score sc ln J) (abs_nonneg g))))) (sqrt_nonneg _)).trans_eq ?_
  ring
#print axioms Central.correction_estimate
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
