import HD44.WinningCells
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Winner
open GaussianPair
variable [NeZero n] [NeZero p] {x : Rows n p} {q : ℝ}

def twice (x : Rows n p) : Fin (p+p) → V n :=
  Fin.append (prj x) (fun j i => -prj x j i)

theorem unit_twice (hx : safe x) (j : Fin (p+p)) :
    ∑ i,twice x j i*twice x j i = 1 := by
  induction j using Fin.addCases <;> simp only [twice,Fin.append_left,Fin.append_right,←sq,neg_sq,GaussianPair.unit hx]

theorem plus_col (x : Rows n p) (j : Fin p) (z : V n) :
    correlatedObservation (twice x) z (Fin.castAdd p j) = linCol x j z := by
  simp only [correlatedObservation,twice,Fin.append_left,lin_eq]

theorem minus_col (x : Rows n p) (j : Fin p) (z : V n) :
    correlatedObservation (twice x) z (Fin.natAdd p j) = -linCol x j z := by
  simp only [correlatedObservation,twice,Fin.append_right,lin_eq,neg_mul,sum_neg_distrib]

theorem twice_cdf (hx : safe x) (t : ℝ) :
    cubeRank x t = gaussianMaxCDF (twice x) t := by
  have e : {z | ∀ j, |linCol x j z| ≤ t} =
      {z | ∀ j, correlatedObservation (twice x) z j ≤ t} := by
    ext z
    constructor
    · intro h j
      induction j using Fin.addCases with
      | left j => rw [plus_col];exact (abs_le.mp (h j)).2
      | right j => rw [minus_col];linarith only [(abs_le.mp (h j)).1]
    intro h j
    have a := h (Fin.castAdd p j)
    have b := h (Fin.natAdd p j)
    rw [plus_col] at a;rw [minus_col] at b
    exact abs_le.mpr ⟨by linarith,a⟩
  unfold cubeRank
  simp only [if_neg (not_exists.mpr hx)]
  exact congrArg (stdPi (Fin n)).real e

theorem signed_law (hx : safe x) (j : Fin (p+p)) :
    (stdPi (Fin n)).map (fun z => correlatedObservation (twice x) z j) = N := by
  rw [show (fun z => correlatedObservation (twice x) z j) =
    (fun z => ∑ i,twice x j i*z i) from rfl,lin_law]
  congr 1
  exact Subtype.ext (by simpa only [sq] using unit_twice hx j)

theorem winner_upper (hx : safe x) (st : s ≤ t) :
    cubeRank x t - cubeRank x s ≤ 2*p * ((t-s)*dens0) := by
  haveI : NeZero (p+p) := ⟨by have := NeZero.pos p;omega⟩
  have interval : N.real (Set.Ioc s t) ≤ (t-s)*dens0 := by
    have b (z : ℝ) (_ : z ∈ Set.Ioc s t) : gaussianPDFReal 0 1 z ≤ dens0 := by
      rw [density]
      exact mul_le_of_le_one_right dens0_pos.le (exp_le_one_iff.mpr (by nlinarith))
    refine (interval_price measurableSet_Ioc (by simp) b).trans_eq ?_
    rw [Real.volume_real_Ioc_of_le st]
  have bound (j : Fin (p+p)) :
      (stdPi (Fin n)).real (winnerStrip (twice x) j s t) ≤ (t-s)*dens0 := by
    let f := fun z => correlatedObservation (twice x) z j
    have mp : MeasurePreserving f (stdPi (Fin n)) N :=
      ⟨by unfold f correlatedObservation;fun_prop,signed_law hx j⟩
    have sub : winnerStrip (twice x) j s t ⊆ f ⁻¹' Set.Ioc s t := fun _ h => h.2
    exact (measureReal_mono sub).trans
      ((mp.measureReal_preimage measurableSet_Ioc.nullMeasurableSet).le.trans interval)
  rw [twice_cdf hx,twice_cdf hx,gaussian_winner_partition _ st]
  refine (sum_le_sum fun j _ => bound j).trans_eq ?_
  simp [two_mul]

theorem continuous_cube (hx : safe x) : Continuous (cubeRank x) := by
  have h : LipschitzWith (⟨2*p*dens0,by have := dens0_pos;positivity⟩ : ℝ≥0) (cubeRank x) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    rw [Real.dist_eq,Real.dist_eq]
    change _ ≤ 2*p*dens0*|u-v|
    rcases le_total u v with q|q
    · rw [abs_of_nonpos (sub_nonpos.mpr q),abs_of_nonpos (sub_nonpos.mpr (cube_mono x hx q))]
      linarith only [winner_upper hx q]
    rw [abs_of_nonneg (sub_nonneg.mpr q),abs_of_nonneg (sub_nonneg.mpr (cube_mono x hx q))]
    linarith only [winner_upper hx q]
  exact h.continuous

theorem survival (hx : safe x) (s : ℝ) :
    1-cubeRank x s ≤ p*gaussTail s := by
  let E := fun j => {z | s < |linCol x j z|}
  let Q := {z | ∀ j, |linCol x j z| ≤ s}
  have q : cubeRank x s = (stdPi (Fin n)).real Q := by
    unfold cubeRank; simp only [if_neg (not_exists.mpr hx)]; rfl
  have sub : Set.univ ⊆ Q ∪ ⋃ j,E j := by
    intro z _
    apply or_iff_not_imp_right.mpr
    intro a j
    exact le_of_not_gt fun h => a (Set.mem_iUnion.mpr ⟨j,h⟩)
  have b := (measureReal_mono (μ:=stdPi (Fin n)) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le E)))
  have f (j) : (stdPi (Fin n)).real (E j) = gaussTail s := tail_one x j (hx j) s
  simp only [f,measureReal_univ_eq_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  linarith only [b,q]

end Winner
end HD44.Six
