import HD44.ObsPolyLift
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}
theorem norm_lower_of_chart (std : standardRows P) (g : withinChart P n M (gram D))
    (small : widthGram n p M 4 ≤ 1/2) (j : Fin p) :
    √((n:ℝ)/2) ≤ columnNorm D j := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have b := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (g j j)).trans small
  rw [(std j).2,abs_le] at b
  have u : (1:ℝ)/2 ≤ gram D j j / n := by linarith
  apply Real.sqrt_le_sqrt
  simpa only [gram,←sq] using (show (n:ℝ)/2 ≤ gram D j j from by
    linarith only [(le_div_iff₀ np).mp u])

theorem bias_of_chart (std : standardRows P) (g : withinChart P n M (gram D)) (small : widthGram n p M 4 ≤ 1/2)
    (loc : s^2 ≤ T*Dsize n p) (tn : 0 ≤ T) (e : T*widthGram n p M 4 ≤ δ/4) (j k : Fin p) :
    |rij D j k| *s^2 ≤ 2*|correl P j k| *s^2 + δ/2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have q := mul_le_mul (norm_lower_of_chart std g small j) (norm_lower_of_chart std g small k)
    (Real.sqrt_nonneg _) (show 0 ≤ columnNorm D j by unfold columnNorm; positivity)
  rw [Real.mul_self_sqrt (by positivity)] at q
  have d := lt_of_lt_of_le (by positivity) q
  have f : |rij D j k| ≤ 2*|gram D j k / n| := by
    have v : rij D j k = gram D j k / (columnNorm D j * columnNorm D k) := by
      simp only [rij,gram,prj,div_mul_div_comm,←sum_div]
    rw [v,abs_div,abs_of_pos d,abs_div,abs_of_pos np,div_le_iff₀ d]
    have h := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*(|gram D j k|/n))
    exact le_trans (le_of_eq (by field_simp)) h
  have z := mul_le_mul_of_nonneg_left (g j k) tn
  have h := mul_le_mul_of_nonneg_right loc (abs_nonneg (gram D j k/n-correl P j k))
  have u := abs_sub_abs_le_abs_sub (gram D j k/n) (correl P j k)
  linarith only [mul_le_mul_of_nonneg_right f (sq_nonneg s),
    mul_le_mul_of_nonneg_right u (sq_nonneg s),z,h,e]

theorem low_of_chart [NeZero m] (law : spectralBounds P κ K)
    (std : standardRows P) (kn : 0 ≤ κ) (kp : 0 < K) (en : 0 ≤ η)
    (atS : located p s η δ K) (h : Location n p s T)
    (small : widthGram n p M 4 ≤ 1/2) (e : T*widthGram n p M 4 ≤ δ/4) (hy : safe D) (g : withinChart P n M (gram D)) :
    cubeRank D s ≤ η/8 := by
  unfold cubeRank
  simp only [if_neg (not_exists.mpr hy)]
  let S := {z|∀ j, |linCol D j z| ≤ s}
  change (stdPi (Fin m)).real S ≤ η/8
  have mm (j) : Measurable (linCol D j) := by unfold linCol;fun_prop
  rcases atS with lo|⟨sl,dp,du,mp,gap,cost⟩
  · let j : Fin p := 0
    refine (measureReal_mono (μ:=stdPi (Fin m)) (show S ⊆ slice D j (Set.Icc (-s) s)
      from fun z hz => abs_le.mp (hz j))).trans ?_
    exact (slice_mass hy j measurableSet_Icc).le.trans lo
  have ms : MeasurableSet S := by
    unfold S
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (mm j).abs measurable_const
  have z := sum_pairs hy law std kn kp en sl dp du gap cost
    (bias_of_chart std g small h.up (zero_le_one.trans h.Ap) e)
  refine empty_bound (fun j => measurableSet_Ioc.preimage (mm j)) ms ?_
    (fun j => slice_mass hy j (A:=GaussianPair.band s) measurableSet_Ioc) z
    (mul_pos (by exact_mod_cast NeZero.pos p) mp)
  intro v hv j bad
  exact (not_lt.mpr ((le_abs_self (linCol D j v)).trans (hv j))) bad.1


end Observed
end Cubic
end Osc
end HD44.Six
