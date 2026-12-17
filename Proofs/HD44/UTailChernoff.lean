import HD44.UTailScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log small_order)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {F : Fin p → Cubic p}
variable {G B A L R t u : ℝ} {d : Cubic p} {j : Fin p}

def fullRadius (G B : ℝ) := B + 4*B*(4*(1+B) + (G+B+2))

theorem fullRadius_nn (gn : 0 ≤ G) (bp : 1 ≤ B) : 0 ≤ fullRadius G B := by
  have bn := zero_le_one.trans bp
  unfold fullRadius
  positivity

theorem untilted_side (sc : d.Scale n P j B)
    (lg : 2 ≤ logInv n p) (kp : 1 ≤ (k:ℝ)) (ko : k ≤ order n p)
    (r : Fin d.count) (G s : ℝ) (ss : |s| = 1) :
    (sample P n).real {X | fullRadius G B ≤ s * d.value X r} ≤
      exp (-((G+B+2)*((k:ℝ)*Dsize n p))) := by
  let u := tailU n p k B
  let v := ∫ x,d.row n r x ∂(P:Measure (Vec p))
  have bp := zero_lt_one.trans_le sc.one
  have up : 0 < u := tailU_pos sc.one kp
  have w : |u*s| = tailU n p k B := by rw [abs_mul,ss,mul_one,abs_of_pos up]
  have cap := tailU_cap sc lg ko w r
  have z := sample_tail (n:=n) P (f:=fun x => u*s*d.row n r x)
    (measurable_const.mul (d.row_m n r)) (fun x => (le_abs_self _).trans (cap x))
    (untilted_row sc r cap) ((G+B+2)*((k:ℝ)*Dsize n p))
  refine (measureReal_mono ?_).trans z
  intro X hx
  change fullRadius G B ≤ s*(d.shift r + ∑ i,d.row n r (X i)) at hx
  simp only [Set.mem_setOf_eq,←mul_sum]
  have c : s*(d.shift r + n*v) ≤ B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,ss,one_mul]
    exact sc.center r
  have ub : u * fullRadius G B = u*B + (4*(1+B)+(G+B+2))*((k:ℝ)*Dsize n p) := by
    unfold u tailU fullRadius
    field_simp
    ring
  have bill := tailU_bill sc.one lg ko w
  dsimp only [v] at c
  linarith only [mul_le_mul_of_nonneg_left hx up.le, mul_le_mul_of_nonneg_left c up.le,ub,bill]

theorem untilted_value (sc : d.Scale n P j B)
    (lg : 2 ≤ logInv n p) (kp : 1 ≤ (k:ℝ)) (ko : k ≤ order n p)
    (r : Fin d.count) (G : ℝ) :
    (sample P n).real {X | fullRadius G B < |d.value X r|} ≤
      2*exp (-((G+B+2)*((k:ℝ)*Dsize n p))) := by
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    (untilted_side sc lg kp ko r G 1 abs_one)
    (untilted_side sc lg kp ko r G (-1) (by norm_num))))
  intro X hx
  simp only [Set.mem_setOf_eq,Set.mem_union,one_mul,neg_one_mul,lt_abs] at *
  rcases hx with h|h
  · exact Or.inl h.le
  · exact Or.inr (by linarith)

end HD44.Six.Osc.Retain
