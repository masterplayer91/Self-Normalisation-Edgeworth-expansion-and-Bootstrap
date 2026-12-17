import SelfNormalized.Section839IntPopLevel
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

namespace Response
variable {D L G H T :ℝ}

/-- The third-order term and the response term have a common central
D^(3/2)/sqrt(n) bound before Gaussian weighting. -/
def polyPrice (M κ η G L : ℝ) :=
  (1+2*M)*price κ (factor η) 3 + G*(1+L)*price κ (factor η) 2

theorem polyPrice_nn (mn:0≤M) (kp:0<κ) (gn:0≤G) (ln:0≤L) :
    0 ≤ polyPrice M κ η G L := by
  have e:=price_nn kp (fac_one η) 2
  have d:=price_nn kp (fac_one η) 3
  unfold polyPrice; positivity

theorem window_price (κ η : ℝ) (p d:ℕ):
    price κ (height η p) d = price κ (factor η) d * (√(logSize 1 p))^d:=by
  unfold height price
  rw [show factor η*√(logSize 1 p)*(1+1/κ)=factor η*(1+1/κ)*√(logSize 1 p) by ring, mul_pow]
  ring

theorem bounded_polyPrice [NeZero n] [NeZero p] (mn:0≤M) (kp:0<κ) (gn:0≤G) (ln:0≤L)
    (sm:logSize n p^3/n ≤ 1) (cap:|g| ≤ G*√(logSize n p)) (hp:0≤H) (hl:H≤L) :
    ((1+2*M)*price κ (height η p) 3+|g| * (1+H)*price κ (height η p) 2)/√n
    ≤ polyPrice M κ η G L := by
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos _)
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have h:√(logSize 1 p)≤√(logSize n p):=sqrt_le_sqrt (by
    unfold logSize; rw [Nat.cast_one,log_one]; linarith only [Real.log_natCast_nonneg n])
  have sz : (√(logSize n p))^3 ≤ √n := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt np.le,show ((√(logSize n p))^3)^2=((√(logSize n p))^2)^3 by ring,sq_sqrt dp.le]
    exact (div_le_one np).mp sm
  have e:=price_nn kp (fac_one η) 2
  have d:=price_nn kp (fac_one η) 3
  rw [window_price,window_price]
  apply (div_le_iff₀ (sqrt_pos.mpr np)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sz (polyPrice_nn mn kp gn ln))
  unfold polyPrice
  refine le_trans (b:= (1+2*M)*(price κ (factor η) 3*(√(logSize n p))^3) +
    G*√(logSize n p)*(1+L)*(price κ (factor η) 2*(√(logSize n p))^2)) ?_ (by apply le_of_eq; ring)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) h 3) d)
      (by positivity))
    (mul_le_mul (mul_le_mul cap (add_le_add le_rfl hl) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) h 2) e) (by positivity) (by positivity))

def populationPrice (M κ K η c B:ℝ):=polyPrice M κ η
  (largeCost κ K η c*stretch κ K η c) (Calibration.energy M (B^4))

theorem populationPrice_nn (mn:0≤M) (kp:0<κ) (cp:0<c) :
    0 ≤ populationPrice M κ K η c B := by
  have en:=norm_positive kp K η
  have rt:=zero_lt_one.trans_le (radius_one (η:=η) (U:=K) kp cp.le)
  exact polyPrice_nn mn kp (by unfold largeCost slopeCost;positivity) (by unfold Calibration.energy;positivity)

variable {ν:ProbabilityMeasure ℝ}
theorem actual_energy_price (mn:0≤M) (wt:boundedWeights ν B):
    Calibration.energy M (fourth ν) ≤ Calibration.energy M (B^4) := by
  have hu : Calibration.factor (fourth ν) ≤ Calibration.factor (B^4) := by
    unfold Calibration.factor
    rw [abs_of_nonneg (show 0 ≤ B^4 by positivity)]
    exact add_le_add le_rfl (fourth_cap wt)
  unfold Calibration.energy
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (factor_pos _).le hu 2) (by positivity)

#print axioms bounded_polyPrice
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
