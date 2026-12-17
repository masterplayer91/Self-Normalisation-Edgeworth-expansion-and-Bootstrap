import HD44.Band
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace GaussianPair
variable {x : Rows n p} {j k' : Fin p}

def pairCost (δ : ℝ) := 4096/δ^2

theorem weak_pair (hx : safe x) (sp : 0 < s) (hr : |rij x j k'| ≤ 1/16)
    (small : |rij x j k'| *s^2 ≤ δ) :
    (stdPi (Fin n)).real (slice x j (band s) ∩ slice x k' (band s)) ≤
      mass s * N.real (wide s δ) := by
  refine joint hx j k' (by linarith) measurableSet_Ioc ?_
  intro z hz hb
  obtain ⟨lo,hi⟩ := expand_band sp hr hz hb
  have d : 8*|rij x j k'| *s ≤ 8*δ/s := (le_div_iff₀ sp).mpr (by linarith)
  exact ⟨by linarith,by linarith⟩

theorem rare_pair (hx : safe x) (sp : 0 < s) (hr : |rij x j k'| ≤ 1/16)
    (dp : 0 < δ) (small : δ ≤ |rij x j k'| *s^2) (dom : |rij x j k'| ≤ 4*|r|) :
    (stdPi (Fin n)).real (slice x j (band s) ∩ slice x k' (band s)) ≤
      mass s * (pairCost δ*r^2) := by
  have q : N.real (Set.Ioi (s/2)) ≤ pairCost δ*r^2 := by
    have e := pow_le_pow_left₀ dp.le
      (small.trans (mul_le_mul_of_nonneg_right dom (sq_nonneg _))) 2
    rw [mul_pow,mul_pow,sq_abs] at e
    rw [pairCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left e
      (show 0 ≤ N.real (Set.Ioi (s/2)) from measureReal_nonneg),
      mul_le_mul_of_nonneg_right (fourth_normal sp) (sq_nonneg r)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (show 0 ≤ mass s from measureReal_nonneg))
  refine joint hx j k' (by linarith) measurableSet_Ioc ?_
  intro z hz hb
  have d := (expand_band sp hr hz hb).1
  change s/2 < z 1
  linarith only [d,mul_le_mul_of_nonneg_right hr sp.le]

theorem pair_bound (hx : safe x) (sl : 1 ≤ s) (dp : 0 < δ) (du : δ ≤ 1/16)
    (en : 0 ≤ η) (gap : N.real (wide s δ) ≤ (1+η/16)*mass s)
    (bias : |rij x j k'| *s^2 ≤ 2*|r| *s^2+δ/2) :
    (stdPi (Fin n)).real (slice x j (band s) ∩ slice x k' (band s)) ≤
      (1+η/16)*mass s^2 + mass s*(pairCost δ*r^2) := by
  have sp := zero_lt_one.trans_le sl
  have mn : 0 ≤ mass s := measureReal_nonneg
  have rp := abs_nonneg (rij x j k')
  have b := le_mul_of_one_le_right rp (one_le_pow₀ (n:=2) sl)
  rcases le_total (|rij x j k'| *s^2) δ with sm|lg
  · refine (weak_pair hx sp (b.trans (sm.trans du)) sm).trans ?_
    have pc : 0 ≤ pairCost δ := by unfold pairCost; positivity
    exact (mul_le_mul_of_nonneg_left gap mn).trans (le_add_of_le_of_nonneg
      (by ring_nf;exact le_rfl) (by positivity))
  have dom : |rij x j k'| ≤ 4*|r| :=
    le_of_mul_le_mul_right (by linarith only [lg,bias]) (show 0 < s^2 by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  rcases le_total |rij x j k'| (1/16) with h|h
  · exact rare_pair hx sp h dp lg dom
  have r2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) (h.trans dom) 2
  rw [mul_pow,sq_abs] at r2
  have c : 1 ≤ pairCost δ*r^2 := by
    rw [pairCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [r2,pow_le_pow_left₀ dp.le du 2]
  refine (measureReal_mono Set.inter_subset_left).trans ?_
  rw [slice_mass hx _ (A:=band s) measurableSet_Ioc]
  exact le_mul_of_one_le_right mn c

end GaussianPair
end HD44.Six
