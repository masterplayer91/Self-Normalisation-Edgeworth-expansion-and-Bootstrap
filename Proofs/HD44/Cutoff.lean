import HD44.NormalBand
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

variable [NeZero n] [NeZero p]
def stepSize (η : ℝ) := min (1/16) (η/16*bottom/topPad)
def intensity (η K : ℝ) := max 1 (pairCost (stepSize η)*K/(η/16*bottom))
def smallLevel (η : ℝ) := η/(16*dens0)
def locationCost (η K : ℝ) := 2 + (1+2*dens0)*
  (intensity η K*exp (1/2)+intensity η K*exp (1/2)/smallLevel η)

theorem step_pos (en : 0 < η) : 0 < stepSize η :=
  lt_min (by norm_num) (div_pos (mul_pos (by positivity) bottom_pos) top_pos)
theorem intensity_one : 1 ≤ intensity η K := le_max_left _ _
theorem level_pos (en : 0 < η) : 0 < smallLevel η :=
  div_pos en (mul_pos (by norm_num) dens0_pos)

theorem large_located (en : 0 < η) (sl : 1 ≤ s) (v : p*mills s = intensity η K) :
    located p s η (stepSize η) K := by
  have dp := step_pos en
  have du : stepSize η ≤ 1/16 := min_le_left _ _
  have mp := mills_pos (zero_lt_one.trans_le sl)
  have q := mass_lower sl
  have ep : 0 < η/16 := by positivity
  refine Or.inr ⟨sl,dp,du,(mul_pos bottom_pos mp).trans_le q,?_,?_⟩
  · have t := (le_div_iff₀ top_pos).mp (show stepSize η ≤ η/16*bottom/topPad from min_le_right _ _)
    linarith only [mass_wide sl dp du,mul_le_mul_of_nonneg_right t mp.le,
      mul_le_mul_of_nonneg_left q ep.le]
  have f := (div_le_iff₀ (mul_pos ep bottom_pos)).mp
    (show pairCost (stepSize η)*K/(η/16*bottom) ≤ intensity η K from le_max_right _ _)
  rw [←v] at f
  linarith only [f,mul_le_mul_of_nonneg_left q (mul_pos ep
    (show 0 < (p:ℝ) by exact_mod_cast NeZero.pos p)).le]

theorem root (u : 1 ≤ C) (h : C*exp (1/2) ≤ p) (n : ℕ) [NeZero n] :
    ∃ s : ℝ, 1 ≤ s ∧ s^2 ≤ 2*Dsize n p ∧ p*mills s = C := by
  let t := √(2*Dsize n p)
  let f := fun z : ℝ => C*z*exp (z^2/2)
  have d := size_lb (n:=n) (p:=p)
  have q : t^2 = 2*Dsize n p := Real.sq_sqrt (by linarith)
  have tp : 1 ≤ t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have cf : Continuous f := by unfold f;fun_prop
  have lb : f 1 ≤ p := by simpa [f] using h
  have ub : (p:ℝ) ≤ f t := by
    unfold f
    rw [q,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Mill.pdim.trans (le_mul_of_one_le_left (exp_nonneg _) (one_le_mul_of_one_le_of_one_le u tp))
  obtain ⟨z,⟨a,b⟩,e⟩ := intermediate_value_Icc tp cf.continuousOn (show (p:ℝ) ∈ Set.Icc _ _ from ⟨lb,ub⟩)
  have zp := zero_lt_one.trans_le a
  refine ⟨z,a,(pow_le_pow_left₀ zp.le b 2).trans_eq q,?_⟩
  rw [←e,mills,neg_div,exp_neg]
  unfold f
  field_simp; ring

theorem scalar_cut (en : 0 < η) (n p : ℕ) [NeZero n] [NeZero p] (rs : goalRate n p ≤ 1)
    (K : ℝ) :
    ∃ s, Mill.Location n p s (locationCost η K) ∧ p*gaussTail s ≤ locationCost η K ∧
      located p s η (stepSize η) K := by
  let c := intensity η K
  let t := smallLevel η
  have co : 1 ≤ c := intensity_one
  have cp := zero_lt_one.trans_le co
  have tp : 0 < t := level_pos en
  have dn := dens0_pos
  have m : 0 < c*exp (1/2)/t := by positivity
  have a : 2 ≤ locationCost η K := by
    change 2 ≤ 2+(1+2*dens0)*(c*exp (1/2)+c*exp (1/2)/t)
    exact le_add_of_nonneg_right (by positivity)
  have d := size_lb (n:=n) (p:=p)
  have b (s : ℝ) (sp : 0 < s) (h : (p:ℝ)*mills s ≤ c*exp (1/2)+c*exp (1/2)/t)
      (sq : s^2 ≤ 2*Dsize n p) :
      Mill.Location n p s (locationCost η K) ∧ p*gaussTail s ≤ locationCost η K := by
    have u : 0 ≤ p*mills s := mul_nonneg (Nat.cast_nonneg _) (mills_pos sp).le
    have f := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+2*dens0 by positivity)

    constructor
    · refine ⟨by linarith,sp,sq.trans (mul_le_mul_of_nonneg_right a (by linarith)),?_,rs⟩
      change ↑p*mills s ≤ 2+(1+2*dens0)*(c*exp (1/2)+c*exp (1/2)/t)
      linarith only [f,mul_nonneg dn.le u]
    change ↑p*gaussTail s ≤ 2+(1+2*dens0)*(c*exp (1/2)+c*exp (1/2)/t)
    have y : gaussTail s ≤ 2*dens0*mills s := gauss_price sp
    linarith only [f,u,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) p)]
  by_cases v : c*exp (1/2) ≤ p
  · obtain ⟨s,sl,sq,r⟩ := root co v n
    have h := b s (zero_lt_one.trans_le sl) (r.le.trans ((le_mul_of_one_le_right cp.le (one_le_exp (by norm_num))).trans (le_add_of_nonneg_right m.le))) sq
    exact ⟨s,h.1,h.2,large_located en sl r⟩
  have vt := lt_of_not_ge v
  let s := min 1 t
  have sp : 0 < s := lt_min zero_lt_one tp
  have sq : s^2 ≤ 2*Dsize n p := by nlinarith [show s ≤ 1 from min_le_left _ _]
  have h : p*mills s ≤ c*exp (1/2)+c*exp (1/2)/t := by
    have q : p*mills s ≤ (p:ℝ)/s := by
      rw [mills,←mul_div_assoc];apply div_le_div_of_nonneg_right _ sp.le
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by nlinarith))
    refine q.trans ?_
    by_cases f : t ≤ 1
    · rw [show s=t from min_eq_right f]
      exact (div_le_div_of_nonneg_right vt.le tp.le).trans (le_add_of_nonneg_left (by positivity))
    rw [show s=1 from min_eq_left (le_of_not_ge f),div_one]
    exact vt.le.trans (le_add_of_nonneg_right m.le)
  have z := b s sp h sq
  refine ⟨s,z.1,z.2,Or.inl ((small_price sp).trans ?_)⟩
  have j : s ≤ η/(16*dens0) := min_le_right _ _
  linarith only [(le_div_iff₀ (by positivity)).mp j]

end GaussianPair
end HD44.Six
