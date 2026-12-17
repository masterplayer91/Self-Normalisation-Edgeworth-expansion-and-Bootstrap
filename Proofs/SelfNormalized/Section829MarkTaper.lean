import SelfNormalized.Section829MarkSlots
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


def mClip (L T u:ℝ) : ℝ := max L (min T u)

theorem mClip_lip (L T u v:ℝ):|mClip L T u-mClip L T v|≤|u-v|:=by
  exact (abs_max_sub_max_le_max ..).trans (max_le (by simp)
    ((abs_min_sub_min_le_max ..).trans (max_le (by simp) le_rfl)))

theorem mClip_bounds (tp:0<T) (u:ℝ):
    |mClip (-T) T u|≤T ∧ |mClip (-T) T u|≤|u| ∧ |mClip (-T) T u-u|≤(2/T)*u^2:=by
  have l:|mClip (-T) T u|≤|u|:=by
    have z:mClip (-T) T 0=0:=by
      rw [mClip,min_eq_right tp.le,max_eq_right (neg_nonpos.mpr tp.le)]
    simpa only [z,sub_zero] using mClip_lip (-T) T u 0
  refine ⟨abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩,l,?_⟩
  by_cases h:|u|≤T
  · rw [mClip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1,sub_self,abs_zero]
    positivity
  have e:|u| * T≤u^2:=(mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg _)).trans_eq
    (by rw [←sq,sq_abs])
  refine (abs_sub ..).trans ((add_le_add l le_rfl).trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ tp]
  linarith only [e]

def mTaper (D t:ℝ):ℝ:=mClip 0 1 ((3*D-t)/D)

theorem mTaper_le (D t:ℝ):|mTaper D t|≤1:=by
  exact abs_le.mpr ⟨(by norm_num:(-1:ℝ)≤0).trans (le_max_left ..),
    max_le zero_le_one (min_le_left ..)⟩

theorem mTaper_one (dp:0<D) (h:t≤2*D):mTaper D t=1:=by
  rw [mTaper,mClip,min_eq_left ((le_div_iff₀ dp).mpr (by linarith)),max_eq_right zero_le_one]

theorem mTaper_zero (dp:0<D) (h:3*D<t):mTaper D t=0:=by
  rw [mTaper,mClip,max_eq_left ((min_le_right ..).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) dp.le))]

theorem mTaper_lip (dp:0<D) (d₀ x y:Rows n p):
    |mTaper D ‖shift d₀ x‖-mTaper D ‖shift d₀ y‖|≤‖nonlin x-nonlin y‖/D:=by
  refine (mClip_lip ..).trans ?_
  rw [←sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos dp,abs_sub_comm]
  exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le ..).trans (shift_nonlin d₀ x y)) dp.le

#print axioms mClip_bounds
#print axioms mTaper_lip
end SelfNormalized.TwoRunBounds.Pop
end
