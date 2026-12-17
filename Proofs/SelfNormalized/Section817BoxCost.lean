import SelfNormalized.Section817BoxResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {n p k:ℕ} {L b ρ:ℝ}

def boxWidth (n p k:ℕ) (L ρ:ℝ):=
    16*k*(1+L)/cushion ρ*(logSize n p^2/n)

theorem width_positive [NeZero n] [NeZero p] [NeZero k] (ln:0≤L) (ru:ρ<1):
    0<boxWidth n p k L ρ:=by
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pk:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  unfold boxWidth;positivity

theorem noise_width [NeZero n] [NeZero p] [NeZero k] (ln:0≤L) (ru:ρ<1):
    let D:=logSize n p
    let v:=jitter n k L ρ D
    2*v*D≤boxWidth n p k L ρ^2 := by
  intro D v
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dh:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dh
  have lo:=mul_le_mul_of_nonneg_left dh
    (by positivity:0≤208*(k:ℝ)^2*D^3*(1+L)^2)
  have hr:=show 0≤48*(k:ℝ)^2*D^4*(1+L)^2 by positivity
  change 2*(104*(k:ℝ)^2*D^2*(1+L)^2/(cushion ρ^2*(n:ℝ)^2))*D ≤
    (16*k*(1+L)/cushion ρ*(D^2/n))^2
  field_simp
  rw [mul_pow (cushion ρ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [lo,hr]

theorem exp_floor [NeZero n] [NeZero p] {x:ℝ} (h:logSize n p≤x) :
    exp (-x) ≤ logSize n p^3/n := by
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have z:log n≤logSize n p:=by
    have pl:=log_nonneg (by exact_mod_cast NeZero.pos p:(1:ℝ)≤p)
    unfold logSize;linarith
  rw [exp_neg]
  have e:(n:ℝ)≤exp x:=by simpa [exp_log pn] using exp_le_exp.mpr (z.trans h)
  exact (one_div (exp x)).symm.le.trans ((one_div_le_one_div_of_le pn e).trans
    (div_le_div_of_nonneg_right (one_le_pow₀ (logSize_ge_one n p)) pn.le))

theorem small_noise [NeZero n] [NeZero p] [NeZero k] (ln:0≤L) (ru:ρ<1):
    noiseCost k (var n k L ρ (logSize n p)) (boxWidth n p k L ρ) ≤
       k*2*(logSize n p^3/n):=by
  have q:0<(var n k L ρ (logSize n p):ℝ):=NNReal.coe_pos.mpr (pos_of_ne_zero
    (var_pos (zero_lt_one.trans_le (logSize_ge_one n p)) ln ru))
  unfold noiseCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [neg_div]
  apply exp_floor
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact noise_width ln ru

def stripCost (k:ℕ) (L b ρ:ℝ):=
    exp (1/2)*((√(2*π))⁻¹ * ((2*(16*k*(1+L)/cushion ρ))*√(π/(contraction b ρ/2))) + 1)

theorem strip_bound [NeZero n] [NeZero p] [NeZero k] (ln:0≤L) (ru:ρ<1)
    (bulk:26*k*logSize n p≤contraction b ρ/2*n):
    strip b ρ (2*boxWidth n p k L ρ) n ≤ stripCost k L b ρ*(logSize n p^3/n) := by
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have dn:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dn
  have pk:1≤(k:ℝ):=by exact_mod_cast NeZero.pos k
  have floor:=exp_floor ((le_mul_of_one_le_left dp.le
    (by linarith:1≤26*(k:ℝ))).trans bulk)
  have t:boxWidth n p k L ρ≤16*k*(1+L)/cushion ρ*(logSize n p^3/n):=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ dn (by decide)) (Nat.cast_nonneg _)) (by positivity)
  unfold strip stripCost
  rw [neg_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left t (by norm_num: (0:ℝ)≤2)) (sqrt_nonneg _)) (by positivity))
      floor) (exp_nonneg _)) ?_
  exact le_of_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit.Motion
