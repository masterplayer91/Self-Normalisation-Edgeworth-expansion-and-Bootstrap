import HD44.RBlockSolveSum
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open Steps Tilt.Jet Tilt.Jet.Score
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {p : ℕ} {I : Finset (Fin p)} {A B R : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {vs : List V} {v : V → Vec p} {w : Vec p}
variable {G : Fin p → Fin p → ℝ} {H : V → Fin p → Fin p → ℝ}

namespace Solve

def growth (B : ℝ) (n : ℕ) : ℝ := 1 + 16 * (n*B)^2

theorem growth_one (B : ℝ) (n : ℕ) : 1 ≤ growth B n :=
  le_add_of_nonneg_right (by positivity)

/-- Induction on differential order for a local fixed-point equation.
The matrix itself need not be small on the entire neighbourhood. -/
theorem recursive (len : vs.length ≤ 4)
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

end HD44.Six.Counts.SparseRank.TrialPoly
