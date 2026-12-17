import HD44.GaussianRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {m k : ℕ} [NeZero m] {S : Set (Vec m)} {h : Vec m} {c B L q : ℝ}


/-- Recentring the exponential-envelope estimate at the natural threshold scale
cancels the loss in the direction vector, even if the threshold stays bounded. -/
def momentExponent (c B L : ℝ) := L + 2*(B*(1+c⁻¹^2))

theorem rescaled_cap (cp : 0 < c) (cq : c ≤ q) (bn : 0 ≤ B)
    (hh : dot h h ≤ B*k/q^2) :
    dot (√(1+q^2) • h) (√(1+q^2) • h) ≤ B*(1+c⁻¹^2)*k := by
  have qp := cp.trans_le cq
  have e := pow_le_pow_left₀ (inv_pos.mpr qp).le (inv_anti₀ cp cq) 2
  rw [dot_scale,←sq,Real.sq_sqrt (by positivity : 0 ≤ 1+q^2)]
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+q^2 by positivity)).trans ?_
  calc
    _ = B*(1+q⁻¹^2)*k := by field_simp;ring
    _ ≤ _ := by gcongr

theorem rescaled_exp (cp : 0 < c) (cq : c ≤ q) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (base : exp (-(L*k)*(1+q^2)) ≤ (freq m).real S)
    (hh : dot h h ≤ B*k/q^2) :
    IntegrableOn (fun x => exp |dot h x|) S (freq m) ∧
    (∫ x in S,exp |dot h x| ∂freq m) ≤
      ((exp (momentExponent c B L))^k+8)*(freq m).real S := by
  let r := √(1+q^2)
  have ro : 1 ≤ r := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_right (a:=(1:ℝ)) (sq_nonneg q))
  have rp := zero_lt_one.trans_le ro
  have b : exp (-(L*k*r^2))/4 ≤ (freq m).real S := by
    rw [show r^2 = 1+q^2 from Real.sq_sqrt (by positivity), ←neg_mul]
    exact (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 4)).trans base
  have a := relative_exp ro (by positivity : 0 ≤ L*k) (rescaled_cap cp cq bn hh) b
  have j (x : Vec m) : |dot (r • h) x|/r = |dot h x| := by
    rw [dot_left,abs_mul,abs_of_pos rp,mul_comm,mul_div_cancel_right₀ _ rp.ne']
  rw [←Real.exp_nat_mul,show (k:ℝ)*momentExponent c B L =
    L*k + 2*(B*(1+c⁻¹^2)*k) by unfold momentExponent; ring]
  change IntegrableOn (fun x => exp (|dot (r • h) x|/r)) S (freq m) ∧
    (∫ x in S,exp (|dot (r • h) x|/r) ∂freq m) ≤
      (exp (L*k + 2*(B*(1+c⁻¹^2)*k)) + 8)*(freq m).real S at a
  simp only [j] at a
  exact a

end HD44.Six.Counts.SparseRank.Tilt.Jet
