import HD44.WYoungSplit
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n k : ℕ} [NeZero n] {f q c B : ℝ} {h : Vec n} {E : Set (Vec n)}

/-- Integrating the likelihood split controls any measurable translated event.
The additive remainder can be selected to match a Gaussian lower bound. -/
theorem young_shift (fp : 0 < f) (fq : f ≤ q) (cn : 0 ≤ c) (bn : 0 ≤ B)
    (low : dot h h ≤ c*k/q^2) (me : MeasurableSet E) :
    (freq n).real {z | z+h ∈ E} ≤
      exp (youngCost f c B)^k * (freq n).real E + exp (-B*k*(1+q^2)) := by
  have e : {z | z+h ∈ E} = {z | h+z ∈ E} := by ext z; simp only [Set.mem_setOf_eq,add_comm z h]
  let M := exp (youngCost f c B)^k
  let D := exp (-B*k*(1+q^2))
  let g := (1+q^2) • h
  have a : Integrable (fun _ => M) ((freq n).restrict E) := integrable_const _
  have b : Integrable (fun z => D * likelihood g z) ((freq n).restrict E) :=
    (like_int g).integrableOn.const_mul D
  rw [e,translated_mass h E me]
  have r := integral_mono (like_int h).integrableOn (a.add b) (young_likelihood fp fq cn bn low)
  rw [integral_add' a b,setIntegral_const,smul_eq_mul,mul_comm _ M,integral_const_mul,
    ←translated_mass g E me] at r
  exact r.trans (add_le_add le_rfl
    (mul_le_of_le_one_right (exp_pos _).le (measureReal_le_one (μ:=freq n))))

theorem young_relative (fp : 0 < f) (fq : f ≤ q) (cn : 0 ≤ c) (bn : 0 ≤ B)
    (low : dot h h ≤ c*k/q^2) (me : MeasurableSet E) (kp : 0 < k)
    (base : exp (-(B*k)*(1+q^2)) ≤ (freq n).real E) :
    (freq n).real {z | z+h ∈ E} ≤
      (2 * exp (youngCost f c B))^k * (freq n).real E := by
  rw [←neg_mul B] at base
  have p := one_le_pow₀ (Real.one_le_exp_iff.mpr (youngCost_nn fp cn bn)) (n:=k)
  have u : (freq n).real E ≤ exp (youngCost f c B)^k * (freq n).real E :=
    le_mul_of_one_le_left measureReal_nonneg p
  refine (young_shift fp fq cn bn low me).trans ((add_le_add le_rfl (base.trans u)).trans ?_)
  rw [←two_mul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) kp.ne')
    (mul_nonneg (zero_le_one.trans p) measureReal_nonneg)

end HD44.Six.Counts.SparseRank.Tiles
