import HD44.RScoreAll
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
variable {f g : V → ℝ}

/-- Leibniz bound retaining the split of the differential order between both factors. -/
theorem split (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (bd : ∀ us ws : List V, us.Sublist vs → ws.Sublist vs →
      us.length + ws.length = vs.length → |jet us f x * jet ws g x| ≤ A) :
    |jet vs (f*g) x| ≤ 2^vs.length * A := by
  induction vs generalizing f g with
  | nil => simpa using bd [] [] (.refl _) (.refl _) rfl
  | cons v vs ih =>
    have a := smooth_along hf v
    have b := smooth_along hg v
    rw [jet,jet_near (Frame.along_prod x hf hg v),jadd (f:=along v f * g)
      (g:=f * along v g) (a.mul hg) (hf.mul b)]
    refine (abs_add_le _ _).trans ((add_le_add
      (ih a hg (fun us ws l r h => bd (v::us) ws (l.cons₂ v) (r.cons v) (by simp;omega)))
      (ih hf b (fun us ws l r h => bd us (v::ws) (l.cons v) (r.cons₂ v) (by simp;omega)))).trans_eq ?_)
    rw [List.length_cons,pow_succ];ring

theorem scalar (a : ℝ) (hf : ContDiffAt ℝ ∞ f x) (vs : List V) :
    jet vs (fun u => a * f u) x = a * jet vs f x := by
  simpa only [zero_mul,add_zero] using jtwo hf hf a 0 vs

theorem constant (a : ℝ) (x : V) (vs : List V) :
    |jet vs (fun _ => a) x| ≤ |a| := by
  induction vs generalizing a with
  | nil => exact le_rfl
  | cons v vs ih =>
    have e : along v (fun _ : V => a) = fun _ => 0 := by
      funext y; simp [along]
    rw [jet,e]
    exact (ih 0).trans (by simp)

theorem shifted (a : ℝ) (hf : ContDiffAt ℝ ∞ f x) (vs : List V) :
    |jet vs (fun u => a - f u) x| ≤ |a| + |jet vs f x| := by
  have e : jet vs (fun u => a - f u) x = jet vs (fun _ => a) x - jet vs f x := by
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using
      jtwo (f:=fun _ => a) contDiffAt_const hf 1 (-1) vs
  rw [e]
  exact (abs_sub _ _).trans (add_le_add_right (constant a x vs) _)

theorem finite {ι : Type} (s : Finset ι) (F : ι → V → ℝ)
    (sm : ∀ i ∈ s, ContDiffAt ℝ ∞ (F i) x)
    (bd : ∀ i ∈ s, |jet vs (F i) x| ≤ A) :
    |jet vs (fun y => ∑ i ∈ s, F i y) x| ≤ s.card * A := by
  have e : (fun y => ∑ i ∈ s, F i y) = fun y => ∑ i : s, F i y := by
    funext y;rw [Finset.univ_eq_attach,Finset.sum_attach s (fun i => F i y)]
  rw [e,jsum (fun i : s => F i) (fun i => sm i i.property)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) (fun (i:s) _ => bd i i.property)).trans_eq
    (by simp))
end Solve

end HD44.Six.Counts.SparseRank.TrialPoly
