import HD44.Contractions
import HD44.RankMeas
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
open Winner GaussianPair
variable {q : ℝ}

def height (x : Rows n p) (j : Fin p) := columnNorm (trim x) j / √(n:ℝ)
def score (x : Rows n p) (j : Fin p) := |∑ i,trim x i j| / √(n:ℝ)
def cutoff (x : Rows n p) (j : Fin p) (t : ℝ) :=
  height x j * inverse (trim x) t

theorem height_nn (x : Rows n p) (j : Fin p) : 0 ≤ height x j := by
  unfold height columnNorm; positivity

theorem decision (gate : Gate (trim x) q η T) (ct : central η t) :
    rawRank (trim x) ≤ t ↔ ∀ j, score x j ≤ cutoff x j t := by
  rw [gate.rank_iff ct]
  apply forall_congr'
  intro j
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have cp : 0 < columnNorm (trim x) j :=
    lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (gate.safeX j))
  unfold component score cutoff height
  rw [abs_div,abs_of_pos cp,div_le_iff₀ cp,div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (sqrt_pos.2 np), mul_comm]

structure Chart (x : Rows n p) (q η T : ℝ) : Prop where
  gate : Gate (trim x) q η T
  small : ∀ j, height x j ≤ 2
  energy : Energy x

theorem chart_of_sample (mn : 0 ≤ M) (en : 0 < η) (std : standardRows P)
    (r : goalRate n p < limit η M K)
    (loc : Location n p q (locationCost η K)) (lo : lowerChart P n M 4 q η)
    (reg : Mill.design P M x) : Chart x q η (locationCost η K) := by
  obtain ⟨r1,r2⟩ := lt_min_iff.mp r
  have tp := cost_pos en K
  have cp : 0 < tolerance η K := lt_min (by norm_num) (div_pos
    (div_pos (step_pos en) (by norm_num)) tp)
  have sm : widthGram n p M 4 ≤ 1 :=
    (width_small mn cp r1).trans ((min_le_left _ _).trans (by norm_num))
  obtain ⟨rs,tiny,_⟩ := smallness mn r2
  have safeT := (safe_both (core_support std reg tiny rs)).2
  have cl := close_trimmed rs reg mn (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨⟨safeT,en,loc.sp,tp,lo _ safeT cl,loc.price⟩,?_,from_design std mn reg rs sm⟩
  intro j
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have e := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (cl j j)).trans sm
  rw [(std j).2] at e
  have u : gram (trim x) j j / n ≤ 2 := by linarith [(abs_le.mp e).2]
  have v := (div_le_iff₀ np).mp u
  simp only [gram, ←sq] at v
  unfold height columnNorm
  rw [div_le_iff₀ (sqrt_pos.mpr np),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt np.le]
  linarith

theorem Chart.change (r : Chart x q η T) (j : Fin p) (ca : central η a)
    (ct : central η t) :
    q*|cutoff x j t-cutoff x j a| ≤ 2*inverseCost η T * |t-a| := by
  have z := r.gate.lipschitz ct ca
  unfold cutoff
  rw [←mul_sub,abs_mul,abs_of_nonneg (height_nn x j),mul_left_comm,mul_assoc]
  exact mul_le_mul (r.small j) z (mul_nonneg r.gate.qp.le (abs_nonneg _)) (by norm_num)

end Correction
end HD44.Six
