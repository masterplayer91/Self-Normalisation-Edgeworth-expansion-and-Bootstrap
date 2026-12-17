import HD44.BandCount
import HD44.Low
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

open Mill
variable [NeZero n] [NeZero p]

theorem sum_pairs (hx : safe x) (law : spectralBounds P κ K)
    (std : standardRows P) (kn : 0 ≤ κ) (kp : 0 < K) (en : 0 ≤ η)
    (sl : 1 ≤ s) (dp : 0 < δ) (du : δ ≤ 1/16)
    (gap : N.real (wide s δ) ≤ (1+η/16)*mass s)
    (cost : pairCost δ*K ≤ η/16*(p*mass s))
    (err : ∀ j k, |rij x j k| *s^2 ≤ 2*|correl P j k| *s^2+δ/2) :
    (∑ j,∑ k,(stdPi (Fin n)).real (slice x j (band s) ∩ slice x k (band s))) ≤
    (1+η/8)*((p:ℝ)*mass s)^2 := by
  have m : 0 ≤ mass s := measureReal_nonneg
  have c : 0 ≤ pairCost δ := by unfold pairCost; positivity
  have q (j) : ∑ k,(stdPi (Fin n)).real (slice x j (band s) ∩ slice x k (band s)) ≤
      p*((1+η/16)*mass s^2) + mass s*(η/16*(p*mass s)) := by
    refine (sum_le_sum (fun k _ => pair_bound hx sl dp du en gap (err j k))).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,←mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (row_energy std law kn kp j) c).trans cost) m)
  refine (sum_le_sum (fun j _ => q j)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def located (p : ℕ) (s η δ K : ℝ) : Prop :=
  N.real (Set.Icc (-s) s) ≤ η/8 ∨
    (1 ≤ s ∧ 0 < δ ∧ δ ≤ 1/16 ∧ 0 < mass s ∧
    N.real (wide s δ) ≤ (1+η/16)*mass s ∧ pairCost δ*K ≤ η/16*(p*mass s))

theorem chart (law : spectralBounds P κ K)
    (std : standardRows P) (kn : 0 ≤ κ) (kp : 0 < K) (en : 0 ≤ η)
    (atS : located p s η δ K) (h : Location n p s T)
    (small : widthGram n p M B ≤ 1/2) (e : T*widthGram n p M B ≤ δ/4) :
    lowerChart P n M B s η := by
  intro y hy g
  unfold cubeRank
  simp only [if_neg (not_exists.mpr hy)]
  let S := {z|∀ j, |linCol y j z| ≤ s}
  change (stdPi (Fin n)).real S ≤ η/8
  have mm (j) : Measurable (linCol y j) := by unfold linCol;fun_prop
  rcases atS with lo|⟨sl,dp,du,mp,gap,cost⟩
  · let j : Fin p := 0
    refine (measureReal_mono (μ:=stdPi (Fin n)) (show S ⊆ slice y j (Set.Icc (-s) s)
      from fun z hz => abs_le.mp (hz j))).trans ?_
    exact (slice_mass hy j measurableSet_Icc).le.trans lo
  have ms : MeasurableSet S := by
    unfold S
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (mm j).abs measurable_const
  have z := sum_pairs hy law std kn kp en sl dp du gap cost
    (bias std g small h.up (zero_le_one.trans h.Ap) e)
  refine empty_bound (fun j => measurableSet_Ioc.preimage (mm j)) ms ?_
    (fun j => slice_mass hy j (A:=band s) measurableSet_Ioc) z
    (mul_pos (by exact_mod_cast NeZero.pos p) mp)
  intro v hv j bad
  exact (not_lt.mpr ((le_abs_self (linCol y j v)).trans (hv j))) bad.1

end GaussianPair
end HD44.Six
