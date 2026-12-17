import SelfNormalized.Section825RunQuad
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

theorem normal_rem (h : |s| ≤ 1) :
    |1-s^2/2-exp (-s^2/2)| ≤ |s|^3 := by
  have g := OrdinaryWildThreeHalves.Section811.exp_sub_one_sub_le (-s^2/2)
  rw [max_eq_right (by linarith [sq_nonneg s]),exp_zero,mul_one] at g
  have b : s^4 ≤ |s|^3 := by
    have k:=mul_le_of_le_one_right (by positivity:0≤|s|^3) h
    rwa [←pow_succ,(by decide:Even 4).pow_abs] at k
  rw [abs_of_nonpos (by linarith [add_one_le_exp (-s^2/2)])]
  linarith only [g,b,show 0≤|s|^3 by positivity]

theorem local_diff (law : runPair ν r) (small : 21 * max |s| |t| ≤ 1) :
    ‖phi (ν:Measure ℝ) (quadPhase s t) - (exp (-s^2/2):ℂ)‖ ≤
      20000*(|s|^3+|s*t|+t^2) := by
  let z:=1-(s^2+2*s*t+(r-1)*t^2)/2
  let m:=max |s| |t|
  have sm : |s|≤1 := by linarith only [small,le_max_left |s| |t|]
  have tm : |t|≤1 := by linarith only [small,le_max_right |s| |t|]
  have mm : m^3≤|s|^3+t^2:=by
    rcases le_total |s| |t| with l|l
    · rw [show m=|t| from max_eq_right l, pow_succ,sq_abs]
      exact (mul_le_of_le_one_right (sq_nonneg _) tm).trans (le_add_of_nonneg_left (by positivity))
    rw [show m=|s| from max_eq_left l]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have gap : |z-(1-s^2/2)| ≤ |s*t|+2*t^2 := by
    unfold z
    rcases law with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      exact abs_le.mpr (by constructor <;> linarith only [sq_nonneg t,neg_le_abs (s*t),le_abs_self (s*t)])
  refine (show ‖phi (ν:Measure ℝ) (quadPhase s t) - (exp (-s^2/2):ℂ)‖ ≤ ‖phi (ν:Measure ℝ) (quadPhase s t) - (z:ℂ)‖ + ‖(z:ℂ) - (exp (-s^2/2):ℂ)‖ from by rw [←dist_eq_norm,←dist_eq_norm,←dist_eq_norm];exact dist_triangle ..).trans ((add_le_add (quad_taylor law small) le_rfl).trans ?_)
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have b:= (abs_sub_le z (1-s^2/2) (exp (-s^2/2))).trans (add_le_add gap (normal_rem sm))
  unfold m at mm
  linarith only [b,mm,show 0≤|s|^3 by positivity,abs_nonneg (s*t),sq_nonneg t]

theorem row_difference (law : ν=runOneLaw ∨ ν=runTwoLaw) (s t : ℝ) :
    ‖phi (ν:Measure ℝ) (quadPhase s t) - (exp (-s^2/2):ℂ)‖ ≤
      20000*(|s|^3+|s*t|+t^2) := by
  by_cases h : 21 * max |s| |t| ≤ 1
  · rcases law with e|e
    · exact local_diff (r:=3) (.inl ⟨e,rfl⟩) h
    exact local_diff (r:=21/5) (.inr ⟨e,rfl⟩) h
  have phi_le : ‖phi (ν:Measure ℝ) (quadPhase s t)‖ ≤ 1 := by
    unfold phi
    simpa only [measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=(ν:Measure ℝ))
        (f:=fun w=>Complex.exp ((quadPhase s t w:ℂ)*Complex.I)) (C:=1)
        (ae_of_all _ fun w=>(Complex.norm_exp_ofReal_mul_I _).le)
  refine (norm_sub_le ..).trans ((add_le_add phi_le le_rfl).trans ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have g : exp (-s^2/2) ≤ 1:=exp_le_one_iff.mpr (by linarith [sq_nonneg s])
  rcases le_total |s| |t| with k|k
  · rw [max_eq_right k] at h
    have l:=pow_le_pow_left₀ (by norm_num: (0:ℝ)≤1/21) (by linarith only [h]:1/21≤|t|) 2
    rw [sq_abs] at l
    linarith only [l,g,abs_nonneg (s*t),show 0≤|s|^3 by positivity]
  rw [max_eq_left k] at h
  have l:=pow_le_pow_left₀ (by norm_num: (0:ℝ)≤1/21) (by linarith only [h]:1/21≤|s|) 3
  linarith only [l,g,abs_nonneg (s*t),sq_nonneg t]

#print axioms row_difference
end SelfNormalized.TwoRunBounds
end
