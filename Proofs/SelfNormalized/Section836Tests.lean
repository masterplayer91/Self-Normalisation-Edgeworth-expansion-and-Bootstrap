import SelfNormalized.Section836Raw
import SelfNormalized.Section836Marks
import SelfNormalized.Section834Pass
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
open OrdinaryWildThreeHalves.AdaptiveSieve.Gate
variable {P : ProbabilityMeasure (Fin p → ℝ)} {b Z U V : ℝ}
variable {x y : Rows n p} {d : Fin p → ℝ} {J : Finset (Fin p)}

def cellCoef (B C H : ℝ) := fourthFactor B + 2*rawCoef C B + centerCoef B + H

/-- A single admission rule suffices for both tests in the conditional
Fourier comparison. The same budget applies to the data and to its refit. -/
theorem retained_tests [NeZero n] (dd : 1 ≤ D) (good : x ∉ originalBad M D)
    (fit : admissibleFit x y D B) (cn : 0 ≤ C)
    (cov : ∀ j l,D^2*(crossTotal (centered y) j l/n-correl P j l)^2 ≤
      C*(colRisk D x j+colRisk D x l))
    (dom : ∀ j,colRisk D x j ≤ d j)
    (bd : ∀ j,b ≤ d j) (hn : 0 ≤ H) (zn : 0 ≤ Z) (cap : D^2*Z ≤ H*b)
    (un : 0 ≤ U) (vn : 0 ≤ V) (ln : 0 ≤ L) (al : 1 ≤ A)
    (large : 16*jointCost U V L (cellCoef B C H) ≤ A)
    (ne : J.Nonempty) (ok : admissible (schedule A 10) d J) :
    let k : ℝ := J.card
    let T := L*(1+k)*√D
    let W := width k U T (blockPower y J) n (gramSquare P y J) (meanSquare y J)
    let Q := fee k V T (blockPower y J) n Z
    W+Q ≤ jointCost U V L (cellCoef B C H)*(1+k)^9*(∑ j ∈ J, d j) ∧
    W ≤ 1/16 ∧ Q ≤ 1/16 := by
  have dp := zero_lt_one.trans_le dd
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have dn (j) := (show 0 ≤ colRisk D x j by unfold colRisk rowFourth;positivity).trans (dom j)
  have lo : 1 ≤ schedule A 10 J.card :=
    one_le_mul_of_one_le_of_one_le al (one_le_pow₀ (by simp))
  have one (j) (hj : j ∈ J) := (le_mul_of_one_le_left (dn j) lo).trans (ok j hj)
  obtain ⟨f,g,h⟩ := local_estimates dd good fit cn cov dom J one
  have nn := sum_nonneg (s:=J) (fun j _ => dn j)
  obtain ⟨j,hj⟩ := ne
  have z := cap.trans (mul_le_mul_of_nonneg_left
    ((bd j).trans (single_le_sum (f:=d) (fun i _ => dn i) hj)) hn)
  refine pass un vn ln np (by unfold blockPower rowFourth;positivity)
    (by unfold gramSquare;positivity) (by unfold meanSquare;positivity) zn dd ?_ ?_
  · have add : 0 ≤ ((fourthFactor B + centerCoef B + H)*J.card +
        2*rawCoef C B)*(∑ i ∈ J,d i) := by
      unfold fourthFactor centerCoef rawCoef;positivity
    unfold cellCoef
    linarith only [f,g,h,z,add]
  · intro i hi
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right large
      (by positivity : 0 ≤ (1+(J.card:ℝ))^10)) (dn i)) (ok i hi)
#print axioms retained_tests
end OrdinaryWildThreeHalves.Calibration.Endpoints
