import HD44.RBlockCostsPrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

namespace Frame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι] {k : ℕ}
variable (d : Frame ι E) (z : E) {g : E → ℝ} {A : Finset ι} {H b : ℝ}

/-- A coordinate absent from the support is inert everywhere. This property
survives further directional derivatives, even off the positive chart. -/
def Supported (d : Frame ι E) (A : Finset ι) (g : E → ℝ) :=
  ∀ i ∉ A, ∀ (x : E) (t : ℝ), g (x + t • d.axis i) = g x

theorem supported_along (hg : d.Supported A g) (v : E) :
    d.Supported A (along v g) := by
  intro i hi x t
  have e : (fun y => g (y + t • d.axis i)) = g := funext fun y => hg i hi y t
  rw [along,←fderiv_comp_add_right,e]
  rfl

/-- Count only active children at every node of the derivative tree. The
value of the word of length zero pays for the node itself. -/
theorem count_cost (hg : d.Supported A g)
    (hb : 1 + (A.card : ℝ) ≤ b)
    (words : ∀ vs : List ι, vs.length ≤ k → |jet (vs.map d.axis) g z| ≤ H) :
    d.cost z k false g ≤ b^k * H := by
  induction k generalizing g with
  | zero =>
    rw [cost,pow_zero,one_mul]
    exact words [] le_rfl
  | succ k ih =>
    have v : |g z| ≤ H := words [] (Nat.zero_le _)
    have hn := (abs_nonneg _).trans v
    have bo : 1 ≤ b := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hb
    have bn := zero_le_one.trans bo
    have bk : 1 ≤ b ^ k := one_le_pow₀ bo
    have hi (i : ι) : d.cost z k false (along (d.axis i) g) ≤ b^k * H :=
      ih (d.supported_along hg _) fun vs hlen => words (i::vs) (Nat.succ_le_succ hlen)
    have off (i : ι) (_ : i ∈ univ) (h : i ∉ A) :
        d.cost z k false (along (d.axis i) g) = 0 := by
      rw [vanish (hg i h),d.zero_cost]
    rw [cost]
    simp only [fee,Bool.false_eq_true,↓reduceIte,zero_mul,add_zero]
    rw [←sum_subset (subset_univ A) off]
    calc
      _ ≤ b^k * H + ∑ _i ∈ A, b^k * H :=
        add_le_add (v.trans (le_mul_of_one_le_left hn bk)) (sum_le_sum fun i _ => hi i)
      _ = (1 + (A.card:ℝ)) * (b^k * H) := by rw [sum_const,nsmul_eq_mul,add_mul,one_mul]
      _ ≤ b * (b^k * H) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Combined cost for words of lengths through ten. Four label occurrences
per step account for the factor forty. -/
def tenPrice (B : ℝ) := 40 * (4*(2+7))^10 * B

theorem tenPrice_one {B : ℝ} (bp : 1 ≤ B) : 1 ≤ tenPrice B :=
  one_le_mul_of_one_le_of_one_le (by norm_num) bp

theorem count_ten {c : ℕ} {S B : ℝ} (cp : 0 < c) (sn : 0 ≤ S) (bp : 1 ≤ B) (hn : 0 ≤ H)
    (hg : d.Supported A g) (hb : 1 + (A.card:ℝ) ≤ TrialPoly.branching 7 c)
    (marks : ∀ i ∈ A,d.mark i ≤ 4*S)
    (words : ∀ vs : List ι, vs.length ≤ 10 → |jet (vs.map d.axis) g z| ≤ B^c * H) :
    d.cost z 10 true g ≤ (1+S) * (tenPrice B ^ c * H) := by
  have lc : d.Local (4*S) g := by
    intro i
    by_cases hi : i ∈ A
    · exact Or.inl (marks i hi)
    exact Or.inr (hg i hi)
  have un := d.count_cost z hg hb words
  have mb := d.mark_bound z (by positivity : 0 ≤ 4*S) lc 10
  have bn := zero_le_one.trans bp
  have br := zero_le_one.trans (TrialPoly.branching_lb (by norm_num : (1:ℝ) ≤ 7) c)
  have h : 40 * TrialPoly.branching 7 c ^ 10 * B^c ≤ tenPrice B ^ c := by
    rw [tenPrice,mul_pow,mul_pow,←pow_mul,Nat.mul_comm,pow_mul]
    have ex := TrialPoly.branching_exponential (by norm_num : (1:ℝ) ≤ 7) cp
    have mx := le_self_pow₀ (show 1 ≤ (40:ℝ) by norm_num) cp.ne'
    gcongr
  refine mb.trans ((mul_le_mul_of_nonneg_left un (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hn) (by positivity))
  have nn : 0 ≤ TrialPoly.branching 7 c ^ 10 * (B^c * H) := by positivity
  norm_num only [Nat.cast_ofNat]
  linarith only [nn]

end Frame
end HD44.Six.Counts.SparseRank.Tilt.Jet
