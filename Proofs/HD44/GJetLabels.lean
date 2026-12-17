import HD44.GJetTensor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


/-- Label multiplicity without removing repetitions in monomials. -/
def timesLabel (t : Tuple p k) (j : Fin p) := ∑ i, if t i = j then (1:ℝ) else 0
def incidence (c : Tuple p k → ℝ) (j : Fin p) := ∑ t, |c t| * timesLabel t j

theorem incidence_nonneg (c : Tuple p k → ℝ) (j : Fin p) : 0 ≤ incidence c j :=
  sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => by split <;> norm_num)

theorem incidence_apply (c : Tuple p k → ℝ) (g : Fin p → ℝ) :
    ∑ j,incidence c j*g j = ∑ t, |c t| * ∑ i,g (t i) := by
  simp only [incidence,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [mul_assoc,←mul_sum]
  congr 1
  simp only [timesLabel,sum_mul]
  rw [sum_comm]
  simp

theorem incidence_mass (c : Tuple p k → ℝ) :
    ∑ j,incidence c j = k*∑ t,|c t| := by
  have e := incidence_apply c (fun _ => 1)
  simpa [←sum_mul,mul_comm] using e

theorem clip6 (n : ℕ) (x : Vec p) (j : Fin p) :
    Osc.clip n x j ^ 6 ≤ x j ^ 6 := by
  unfold Osc.clip core
  split
  · rw [zero_pow (by decide : 6 ≠ 0)];positivity
  · exact le_rfl

theorem point_four (n : ℕ) (x : Vec p) (t : Tuple p 4) :
    |mon4 (Osc.clip n x) t| ≤ ∑ i,(1+(x (t i))^6) := by
  let y := Osc.clip n x
  have a := Correction.triple (y (t 0)) (y (t 1)) 1
  have b := Correction.triple (y (t 2)) (y (t 3)) 1
  have z : 0 ≤ (y (t 0)*y (t 1))^2+(y (t 2)*y (t 3))^2 := by positivity
  simp [mon4,Fin.sum_univ_succ]
  change |y (t 0)*y (t 1)*y (t 2)*y (t 3)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [a,b,z,sq_nonneg (y (t 0)*y (t 1)+y (t 2)*y (t 3)),
    sq_nonneg (y (t 0)*y (t 1)-y (t 2)*y (t 3)),clip6 n x (t 0),clip6 n x (t 1),
    clip6 n x (t 2),clip6 n x (t 3)]

theorem point_six (n : ℕ) (x y : Vec p) (t : Tuple p 6) :
    |mon6 (Osc.clip n x) (Osc.clip n y) t| ≤
      (∑ i,(1+x (t i)^6)) + ∑ i,(1+y (t i)^6) := by
  let u := Osc.clip n x
  let v := Osc.clip n y
  let s := u (t 0)*u (t 1)*u (t 2)
  let r := v (t 3)*v (t 4)*v (t 5)
  have a : s^2 ≤ x (t 0)^6+x (t 1)^6+x (t 2)^6 := (Correction.triple ..).trans
    (add_le_add (add_le_add (clip6 n x _) (clip6 n x _)) (clip6 n x _))
  have b : r^2 ≤ y (t 3)^6+y (t 4)^6+y (t 5)^6 := (Correction.triple ..).trans
    (add_le_add (add_le_add (clip6 n y _) (clip6 n y _)) (clip6 n y _))
  have c : |s*r| ≤ s^2+r^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s+r),sq_nonneg (s-r)]
  change |s*r| ≤ _
  simp [Fin.sum_univ_succ]
  linarith only [a,b,c,show 0 ≤ x (t 3)^6 by positivity,show 0 ≤ x (t 4)^6 by positivity,
    show 0 ≤ x (t 5)^6 by positivity,show 0 ≤ y (t 0)^6 by positivity,
    show 0 ≤ y (t 1)^6 by positivity,show 0 ≤ y (t 2)^6 by positivity]

end HD44.Six.Counts.SparseRank.Tilt.Jet
