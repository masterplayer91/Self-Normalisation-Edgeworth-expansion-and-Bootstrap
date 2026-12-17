import SelfNormalized.Section836Means
import SelfNormalized.Section836Geometry
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)}
variable {x y : Rows n p} {d : Fin p → ℝ}
def rawCoef (C B : ℝ) := 2*(C + centerCoef B ^ 2)

theorem cross_bias [NeZero n] (y : Rows n p) (j l : Fin p) :
    crossTotal y j l / n = crossTotal (centered y) j l / n +
      (rawTotal y j/n)*(rawTotal y l/n) := by
  rw [cross_identity]
  ring

theorem raw_entry [NeZero n] (j l : Fin p)
    (h : D^2*(crossTotal (centered y) j l/n-correl P j l)^2 ≤ C*(d j+d l))
    (hj : D*(rawTotal y j/n)^2 ≤ centerCoef B*d j)
    (hl : D*(rawTotal y l/n)^2 ≤ centerCoef B*d l)
    (dp : 0 ≤ D) (jn : 0 ≤ d j) (ln : 0 ≤ d l) (ls : d l ≤ 1) :
    D^2*(crossTotal y j l/n-correl P j l)^2 ≤ rawCoef C B*(d j+d l) := by
  have v := mul_le_mul hj hl (by positivity) (by unfold centerCoef;positivity)
  have q := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right jn ls) (sq_nonneg (centerCoef B))
  rw [cross_bias]
  unfold rawCoef
  have id : 0 ≤ (D*((crossTotal (centered y) j l/n-correl P j l) -
      rawTotal y j/n*(rawTotal y l/n)))^2 := sq_nonneg _
  linarith only [h,id,v,q,mul_nonneg (sq_nonneg (centerCoef B)) ln]

def gramSquare (P : ProbabilityMeasure (Fin p → ℝ)) (y : Rows n p) (J : Finset (Fin p)) :=
  ∑ j ∈ J, ∑ l ∈ J, (crossTotal y j l/n - correl P j l)^2

def meanSquare (y : Rows n p) (J : Finset (Fin p)) := ∑ j ∈ J,(rawTotal y j/n)^2
def blockPower (y : Rows n p) (J : Finset (Fin p)) := ∑ j ∈ J,rowFourth y j

theorem gram_square_sum [NeZero n] (J : Finset (Fin p)) (dp : 0 ≤ D) (dn : ∀ j,0 ≤ d j)
    (ok : ∀ j ∈ J,d j ≤ 1)
    (avg : ∀ j,D*(rawTotal y j/n)^2 ≤ centerCoef B*d j)
    (cov : ∀ j l,D^2*(crossTotal (centered y) j l/n-correl P j l)^2 ≤ C*(d j+d l)) :
    D^2*gramSquare P y J ≤ 2*rawCoef C B*J.card*(∑ j ∈ J,d j) := by
  unfold gramSquare
  simp only [mul_sum]
  refine le_trans (b:=∑ j ∈ J,∑ l ∈ J,rawCoef C B*(d j+d l)) ?_ ?_
  · exact sum_le_sum (fun j _ => sum_le_sum (fun l hl =>
      raw_entry j l (cov j l) (avg j) (avg l) dp (dn j) (dn l) (ok l hl)))
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem local_estimates [NeZero n] (dd : 1 ≤ D) (good : x ∉ originalBad M D)
    (fit : admissibleFit x y D B) (cn : 0 ≤ C)
    (cov : ∀ j l,D^2*(crossTotal (centered y) j l/n-correl P j l)^2 ≤
      C*(colRisk D x j+colRisk D x l))
    (dom : ∀ j,colRisk D x j ≤ d j)
    (J : Finset (Fin p)) (ok : ∀ j ∈ J,d j ≤ 1) :
    D^3*blockPower y J/(n:ℝ)^2 ≤ fourthFactor B*(∑ j ∈ J,d j) ∧
    D^2*gramSquare P y J ≤ 2*rawCoef C B*J.card*(∑ j ∈ J,d j) ∧
    D*meanSquare y J ≤ centerCoef B*(∑ j ∈ J,d j) := by
  have dp := zero_lt_one.trans_le dd
  have avg (j) := (mean_budget dd good fit j).trans
    (mul_le_mul_of_nonneg_left (dom j) (by unfold centerCoef;positivity))
  have dn (j) := (show 0 ≤ colRisk D x j by unfold colRisk rowFourth;positivity).trans (dom j)
  refine ⟨?_,gram_square_sum J dp.le dn ok avg (fun j l =>
    (cov j l).trans (mul_le_mul_of_nonneg_left (add_le_add (dom j) (dom l)) cn)),?_⟩
  · unfold blockPower
    rw [mul_sum,sum_div,mul_sum]
    refine sum_le_sum (fun j _ => ?_)
    have a : D^3/(n:ℝ)^2 * rowFourth x j ≤ d j :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ D^3/(n:ℝ))).trans (dom j)
    calc
      _ = D^3/(n:ℝ)^2 * rowFourth y j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (raw_four fit j) (by positivity)
      _ = fourthFactor B * (D^3/(n:ℝ)^2*rowFourth x j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by unfold fourthFactor;positivity)
  · unfold meanSquare
    rw [mul_sum,mul_sum]
    exact sum_le_sum (fun j _ => avg j)
#print axioms local_estimates
end OrdinaryWildThreeHalves.Calibration.Endpoints
