import HD44.RBlockSolveJet
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly.Ten
open OrdinaryWildThreeHalves (Vec)
open Steps Tilt.Jet Tilt.Jet.Score
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p : ℕ} {I : Finset (Fin p)} {A B R : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {v : V → Vec p} {w : Vec p}
variable {G : Fin p → Fin p → ℝ} {H : V → Fin p → Fin p → ℝ}

open HD44.Six.Counts.SparseRank.TrialPoly.Solve (scalar split finite shifted)

namespace Solve

theorem entry (sh : ContDiffAt ℝ ∞ H x) (i j : Fin p) :
    ContDiffAt ℝ ∞ (fun u => H u i j) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp sh i) j

theorem smooth (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x)
    (I : Finset (Fin p)) (w : Vec p) :
    ContDiffAt ℝ ∞ (fun u => ∑ i ∈ I, ∑ j ∈ I, w i * H u i j * v u j) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (contDiffAt_const.mul (entry sh i j)).mul (contDiffAt_pi.mp sv j)

/-- In a product with a factor vanishing at the base point, only strictly
lower-order derivatives of the other factor can contribute. -/
theorem prod (len : vs.length ≤ 10) (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x)
    (hz : H x = 0) (bp : 0 ≤ B) (ap : 0 ≤ A)
    (bh : ∀ us : List V, us.Sublist vs → ∀ i ∈ I, ∀ j ∈ I, |jet us (fun u => H u i j) x| ≤ B)
    (bv : ∀ us : List V, us.Sublist vs → us.length < vs.length →
       ∀ j ∈ I, |jet us (fun u => v u j) x| ≤ A)
    (i : Fin p) (hi : i ∈ I) (j : Fin p) (hj : j ∈ I) :
    |jet vs (fun u => H u i j * v u j) x| ≤ 1024 * (B*A) := by
  refine (Solve.split (f:=fun u => H u i j) (g:=fun u => v u j)
    (entry sh i j) (contDiffAt_pi.mp sv j) (A:=B*A) ?_).trans ?_
  · intro us ws l r h
    by_cases t : us = []
    · subst us;simpa [jet,hz] using (mul_nonneg bp ap)
    rw [abs_mul]
    have := List.length_pos_of_ne_nil t
    exact mul_le_mul (bh us l i hi j hj) (bv ws r (by omega) j hj) (abs_nonneg _) bp
  · exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) len).trans_eq (by norm_num))
      (mul_nonneg bp ap)

theorem contraction (len : vs.length ≤ 10) (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x)
    (hz : H x = 0) (bp : 0 ≤ B) (rp : 0 ≤ R) (ap : 0 ≤ A)
    (bw : ∀ i ∈ I, |w i| ≤ R)
    (bh : ∀ us : List V, us.Sublist vs → ∀ i ∈ I, ∀ j ∈ I, |jet us (fun u => H u i j) x| ≤ B)
    (bv : ∀ us : List V, us.Sublist vs → us.length < vs.length →
       ∀ j ∈ I, |jet us (fun u => v u j) x| ≤ A) :
    |jet vs (fun u => ∑ i ∈ I, ∑ j ∈ I, w i * H u i j * v u j) x|
      ≤ I.card * (I.card * (R * (1024 * (B*A)))) := by
  have sm (i j : Fin p) : ContDiffAt ℝ ∞ (fun u => w i * H u i j * v u j) x :=
    (contDiffAt_const.mul (entry sh i j)).mul (contDiffAt_pi.mp sv j)
  refine finite I (fun i u => ∑ j ∈ I, w i * H u i j * v u j)
    (fun i _ => ContDiffAt.sum fun j _ => sm i j) ?_
  intro i hi
  refine finite I (fun j u => w i * H u i j * v u j) (fun j _ => sm i j) ?_
  intro j hj
  simp only [mul_assoc (w i)]
  rw [scalar (w i) (f:=fun u => H u i j * v u j)
    ((entry sh i j).mul (contDiffAt_pi.mp sv j)),abs_mul]
  exact mul_le_mul (bw i hi) (prod len sv sh hz bp ap bh bv i hi j hj) (abs_nonneg _) rp

end Solve


namespace Solve

def growth (B : ℝ) (n : ℕ) : ℝ := 1 + 1024 * (n*B)^2

theorem growth_one (B : ℝ) (n : ℕ) : 1 ≤ growth B n :=
  le_add_of_nonneg_right (by positivity)

/-- Induction on differential order for a local fixed-point equation.
The matrix itself need not be small on the entire neighbourhood. -/
theorem recursive (len : vs.length ≤ 10)
    (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x) (hz : H x = 0)
    (eq : ∀ i ∈ I, ∀ᶠ u in 𝓝 x, v u i = w i - ∑ j ∈ I, ∑ k ∈ I, G i j * H u j k * v u k)
    (bp : 1 ≤ B) (rp : 1 ≤ R) (bw : ∀ i ∈ I, |w i| ≤ R)
    (bg : ∀ i ∈ I, ∀ j ∈ I, |G i j| ≤ B)
    (bh : ∀ us : List V, us.Sublist vs → ∀ i ∈ I, ∀ j ∈ I, |jet us (fun u => H u i j) x| ≤ B)
    (d : ℕ) :
    ∀ us : List V, us.Sublist vs → us.length ≤ d →
      ∀ i ∈ I, |jet us (fun u => v u i) x| ≤ growth B I.card ^ d * R := by
  have rn := zero_le_one.trans rp
  have bn := zero_le_one.trans bp
  have gn := growth_one B I.card
  induction d with
  | zero =>
    intro us _ len0 i hi
    have e := (eq i hi).self_of_nhds
    simp only [hz,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,sub_zero] at e
    rw [List.eq_nil_of_length_eq_zero (by omega : us.length = 0),jet,e,pow_zero,one_mul]
    exact bw i hi
  | succ d ih =>
    intro us hu lu i hi
    have gp := one_le_pow₀ (n:=d) gn
    have a := le_mul_of_one_le_left rn gp
    have eg : (fun u => v u i) =ᶠ[𝓝 x]
        (fun u => w i - ∑ j ∈ I, ∑ k ∈ I, G i j * H u j k * v u k) := eq i hi
    rw [jet_near eg]
    refine (shifted (w i) (smooth sv sh I (G i)) us).trans ?_
    have b := contraction (hu.length_le.trans len) sv sh hz bn bn (rn.trans a)
      (bg i hi) (fun ws hw => bh ws (hw.trans hu))
      (fun ws hw lw => ih ws (hw.trans hu) (by omega))
    refine (add_le_add ((bw i hi).trans a) b).trans_eq ?_
    rw [pow_succ]
    generalize growth B I.card ^ d = t
    unfold growth
    ring

end Solve


/-- One dimension-independent exponential base for ten derivatives. -/
def solvePrice (B : ℝ) := (4 * (1 + 1024*B^2))^10

theorem solvePrice_one (bp : 1 ≤ B) : 1 ≤ solvePrice B := by
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (le_add_of_nonneg_right (by positivity)))

namespace Solve

lemma absorb (B : ℝ) (n : ℕ) : growth B n ^ 10 ≤ solvePrice B ^ n := by
  unfold solvePrice
  rw [←pow_mul,mul_comm 10 n,pow_mul]
  refine pow_le_pow_left₀ (zero_le_one.trans (growth_one B n)) ?_ _
  by_cases z : n = 0
  · simp [growth,z]
  have nn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have sn : (n:ℝ)^2 ≤ 4^n := by
    refine (pow_le_pow_left₀ (by positivity) nn 2).trans_eq ?_
    rw [←pow_mul,mul_comm n 2,pow_mul]
    norm_num
  have p : 1 ≤ 1+1024*B^2 := le_add_of_nonneg_right (by positivity)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ p z) (by positivity))
  unfold growth
  linarith only [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 4),
    mul_le_mul_of_nonneg_right sn (sq_nonneg B)]

lemma last (n : ℕ) (bp : 1 ≤ B) (R : ℝ) :
    |(1:ℝ)/2| * (n * (n * (R * (1024 * (B*(growth B n ^ 9 * R))))))
       ≤ solvePrice B ^ n * R^2 := by
  have gn := zero_le_one.trans (growth_one B n)
  have bn := zero_le_one.trans bp
  have cmp : |(1:ℝ)/2| * (n * (n * (R * (1024 * (B*(growth B n ^ 9 * R)))))) =
      (512*n^2*B) * (growth B n ^ 9 * R^2) := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
  rw [cmp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (absorb B n) (sq_nonneg R))
  have c : 512*(n:ℝ)^2*B ≤ growth B n := by
    unfold growth
    linarith only [mul_le_mul_of_nonneg_left (show B ≤ B^2 by nlinarith) (sq_nonneg (n:ℝ)),
      mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg B)]
  refine (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ growth B n ^ 9 * R^2)).trans_eq ?_
  ring

end Solve


/-- Uniform control of the quadratic correction on a principal block.
The vanishing perturbation reduces its tenth jet to ninth jets of the
local solution of the linear system. -/
theorem solve_bound (len : vs.length ≤ 10)
    (sv : ContDiffAt ℝ ∞ v x) (sh : ContDiffAt ℝ ∞ H x) (hz : H x = 0)
    (eq : ∀ i ∈ I, ∀ᶠ u in 𝓝 x, v u i = w i - ∑ j ∈ I, ∑ k ∈ I, G i j * H u j k * v u k)
    (bp : 1 ≤ B) (rp : 1 ≤ R) (bw : ∀ i ∈ I, |w i| ≤ R)
    (bg : ∀ i ∈ I, ∀ j ∈ I, |G i j| ≤ B)
    (bh : ∀ us : List V, us.Sublist vs → ∀ i ∈ I, ∀ j ∈ I, |jet us (fun u => H u i j) x| ≤ B) :
    |jet vs (fun u => (1/2) * ∑ i ∈ I, ∑ j ∈ I, w i * H u i j * v u j) x|
      ≤ solvePrice B ^ I.card * R^2 := by
  have a := Solve.recursive len sv sh hz eq bp rp bw bg bh 9
  have rn := zero_le_one.trans rp
  have b := Solve.contraction len sv sh hz (zero_le_one.trans bp) rn
    (mul_nonneg (pow_nonneg (zero_le_one.trans (Solve.growth_one B I.card)) 9) rn)
    bw bh (fun us hu lu => a us hu (by omega))
  rw [scalar (1/2) (Solve.smooth sv sh I w),abs_mul]
  exact (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans (Solve.last I.card bp R)


end HD44.Six.Counts.SparseRank.TrialPoly.Ten
