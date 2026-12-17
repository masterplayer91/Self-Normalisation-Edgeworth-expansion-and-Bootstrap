import HD44.JetReduction
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}

open GaussianPair Winner
open scoped Topology
structure Tuning (η M K B A H J L δ : ℝ) : Prop where
  constants : Constants η J A L δ
  price : Prices η M J (locationCost η K) A δ
  lp : 1 ≤ L
  base : 5*√(8*B) ≤ J
  strip : L^2/2*δ ≤ 1/2
  move : motion η (locationCost η K) J A L ≤ L^2/2
  cutoff : H*δ ≤ 1/4
  coefficient : H+4*H*slotC M ≤ L^2/2

theorem room_small (en : 0 < η) (J A L H : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), J*√δ ≤ 1/8 ∧
      J*√δ + (9*L+scale J A)*δ ≤ η/2 ∧ L^2/2*δ ≤ 1/2 ∧ H*δ ≤ 1/4 := by
  have c₁ : ContinuousAt (fun t : ℝ => J*√t) 0 := by fun_prop
  have c₂ : ContinuousAt (fun t : ℝ => J*√t+(9*L+scale J A)*t) 0 := by fun_prop
  have c₃ : ContinuousAt (fun t : ℝ => L^2/2*t) 0 := by fun_prop
  have c₄ : ContinuousAt (fun t : ℝ => H*t) 0 := by fun_prop
  filter_upwards [c₁.eventually (gt_mem_nhds (b:=(1:ℝ)/8) (by norm_num)),
    c₂.eventually (gt_mem_nhds (b:=η/2) (by simpa using half_pos en)),
    c₃.eventually (gt_mem_nhds (b:=(1:ℝ)/2) (by norm_num)),
    c₄.eventually (gt_mem_nhds (b:=(1:ℝ)/4) (by norm_num))] with t a b c d
  exact ⟨le_of_lt a, le_of_lt b, le_of_lt c, le_of_lt d⟩

theorem tuning (en : 0 < η) (ap : 1 ≤ A) (M K B H : ℝ) :
    ∀ᶠ J in atTop, ∀ᶠ L in atTop, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Tuning η M K B A H J L δ := by
  obtain ⟨j,d,dp,u⟩ := choose_prices M en K
  have tp := cost_pos en K
  have ip := Winner.inv_pos en tp
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (5*√(8*B))] with J j₀ j₁
  have jp := u.base.trans j₀
  have sn : 0 ≤ scale J A := by unfold scale; exact mul_nonneg (by linarith) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (8*scale J A + 2*J^2),
     eventually_ge_atTop (40*inverseCost η (locationCost η K)),
     eventually_ge_atTop (2*(H+4*H*slotC M))] with L lp wide inv h
  have mild : motion η (locationCost η K) J A L ≤ L^2/2 := by
    have a : scale J A ≤ L := by nlinarith [sq_nonneg J]
    unfold motion
    linarith only [mul_le_mul_of_nonneg_left a ip.le,
      mul_le_mul_of_nonneg_right inv (zero_le_one.trans lp)]
  have h' : H+4*H*slotC M ≤ L^2/2 := by nlinarith
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds dp),
    mem_nhdsWithin_of_mem_nhds (room_small en J A L H)] with δ pd sm e
  rcases e with ⟨e₁,e₂,e₃,e₄⟩
  have prices : Prices η M J (locationCost η K) A δ :=
    ⟨jp,u.wide.trans j₀,u.obs.trans j₀,u.fit.trans j₀,u.exc.trans j₀,
      (mul_le_mul_of_nonneg_left (le_of_lt sm) tp.le).trans u.room,ap⟩
  exact ⟨⟨en,by linarith,zero_le_one.trans ap,lt_of_lt_of_le zero_lt_one lp,
    pd,e₁,e₂,wide⟩,prices,lp,j₁,e₃,mild,e₄,h'⟩

end Correction
end HD44.Six
