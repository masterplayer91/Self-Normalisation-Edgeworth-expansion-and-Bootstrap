import HD44.Cube
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Winner
open GaussianPair
variable [NeZero n] [NeZero p] {x : Rows n p} {q : ℝ}

def span (η T : ℝ) := 16*dens0*T/η
def inverseCost (η T : ℝ) := 8*(span η T*exp (span η T))/η

structure Gate (x : Rows n p) (q η T : ℝ) : Prop where
  safeX : safe x
  ep : 0 < η
  qp : 0 < q
  tp : 0 < T
  low : cubeRank x q ≤ η/8
  price : p*(exp (-q^2/2)/q) ≤ T

theorem span_pos (ep : 0 < η) (tp : 0 < T) : 0 < span η T := by
  have := dens0_pos
  unfold span; positivity
theorem inv_pos (ep : 0 < η) (tp : 0 < T) : 0 < inverseCost η T := by
  have := span_pos ep tp
  unfold inverseCost; positivity

theorem Gate.start (h : Gate x q η T) (l : η/4 ≤ cubeRank x t) : q < t := by
  by_contra! ht
  linarith only [cube_mono x h.safeX ht,h.low,l,h.ep]

theorem Gate.range (h : Gate x q η T) (qt : q ≤ t) (hi : cubeRank x t ≤ 1-η/4) :
    (t-q)*t ≤ span η T := by
  have tp := h.qp.trans_le qt
  let b := (t^2-q^2)/2
  have up : η/4 ≤ p*(2*dens0*(exp (-t^2/2)/t)) :=
    (show η/4 ≤ 1-cubeRank x t by linarith only [hi]).trans
      ((survival h.safeX t).trans (mul_le_mul_of_nonneg_left (gauss_price tp) (Nat.cast_nonneg _)))
  have e : p*(2*dens0*(exp (-t^2/2)/t))*exp b =
      2*dens0*(p*(exp (-q^2/2)/t)) := by
    rw [mul_assoc,mul_assoc,div_mul_eq_mul_div,←exp_add,show -t^2/2+b = -q^2/2 by unfold b;ring]
    ring
  have z := mul_le_mul_of_nonneg_right up (exp_nonneg b)
  rw [e] at z
  have v := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (exp_nonneg (-q^2/2)) h.qp qt) (Nat.cast_nonneg (α:=ℝ) p)).trans h.price
  have y := z.trans (mul_le_mul_of_nonneg_left v (mul_nonneg (by norm_num) dens0_pos.le))
  rw [span,le_div_iff₀ h.ep]
  have l : (t-q)*t ≤ 2*exp b := by
    have f := add_one_le_exp b
    have i : (t-q)*t ≤ 2*b := by unfold b; nlinarith only [mul_nonneg (sub_nonneg.mpr qt) h.qp.le]
    linarith only [i,f]
  linarith only [mul_le_mul_of_nonneg_right l h.ep.le,y]

theorem Gate.secant (h : Gate x q η T) (st : s ≤ t)
    (lo : η/4 ≤ cubeRank x s) (hi : cubeRank x t ≤ 1-η/4) :
    q*(t-s) ≤ inverseCost η T*(cubeRank x t-cubeRank x s) := by
  haveI : NeZero (p+p) := ⟨by have := NeZero.pos p;omega⟩
  have qs := (h.start lo).le
  have qt := qs.trans st
  have tp := h.qp.trans_le qt
  have d := gaussian_secant_lower (twice x) (unit_twice h.safeX) qs st
  rw [←twice_cdf h.safeX,←twice_cdf h.safeX,←twice_cdf h.safeX,max_eq_right tp.le] at d
  have qd := h.range qt hi
  have f := (mul_le_mul_of_nonneg_left qt (sub_nonneg.mpr qt)).trans qd
  have g := mul_le_mul f (exp_le_exp.mpr qd) (exp_nonneg _) (span_pos h.ep h.tp).le
  have u := mul_le_mul_of_nonneg_right g (sub_nonneg.mpr (cube_mono x h.safeX st))
  have a : η/8 ≤ cubeRank x s - cubeRank x q := by linarith only [lo,h.low]
  have b := (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr st)).trans d
  rw [inverseCost,div_mul_eq_mul_div,le_div_iff₀ h.ep]
  linarith only [u,mul_le_mul_of_nonneg_left b h.qp.le]

theorem Gate.root (h : Gate x q η T) (lo : η/4 ≤ a) (hi : a ≤ 1-η/4) :
    ∃ s,cubeRank x s = a := by
  let t := q + 8*p*dens0/η
  have ep := h.ep
  have dp := dens0_pos
  have qt : q ≤ t := le_add_of_nonneg_right (by positivity)
  have tp := h.qp.trans_le qt
  have v : 1-cubeRank x t ≤ p*(2*dens0*(exp (-t^2/2)/t)) :=
    (survival h.safeX t).trans (mul_le_mul_of_nonneg_left (gauss_price tp) (Nat.cast_nonneg _))
  have b : p*(2*dens0*(exp (-t^2/2)/t)) ≤ η/4 := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ tp]
    have e : 8*p*dens0 ≤ t*η :=
      (div_le_iff₀ ep).mp (le_add_of_nonneg_left h.qp.le)
    have z := exp_le_one_iff.mpr (show -t^2/2 ≤ 0 by nlinarith)
    rw [←mul_assoc]
    refine (mul_le_of_le_one_right (by positivity) z).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm η t]
    exact (by ring : p*(2*dens0)*4 = 8*p*dens0).le.trans e
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc qt (continuous_cube h.safeX).continuousOn
    (show a ∈ Set.Icc (cubeRank x q) (cubeRank x t) from
      ⟨by linarith [h.low],by linarith only [v,b,hi]⟩)
  exact ⟨s,hs⟩

end Winner
end HD44.Six
