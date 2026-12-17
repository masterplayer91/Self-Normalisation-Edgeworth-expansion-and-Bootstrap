import SelfNormalized.Section826ChartLocal
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalGaussian (spectrum normalize_matrix standardized)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
open scoped Topology ContDiff
variable {R S:Entries p} {κ U η D b ε:ℝ}

def chartSet (R:Entries p) (η ε:ℝ) : Set (Entries p × ℝ):=
  {u|‖u.1-R‖≤ε ∧ u.2∈Icc η (1-η) ∧ ∀i j,u.1 i j=u.1 j i}

theorem chart_compact (R:Entries p) (η ε:ℝ):IsCompact (chartSet R η ε):=by
  have closed:IsClosed {u:Entries p×ℝ|∀i j,u.1 i j=u.1 j i}:=by
    simp only [setOf_forall];apply isClosed_iInter; intro i
    apply isClosed_iInter; intro j; apply isClosed_eq <;> fun_prop
  have eq:chartSet R η ε=((Metric.closedBall R ε) ×ˢ (Icc η (1-η))) ∩
      {u:Entries p×ℝ|∀i j,u.1 i j=u.1 j i}:=by
    ext u;simp only [chartSet,mem_setOf_eq,mem_inter_iff,mem_prod,Metric.mem_closedBall,
      dist_eq_norm,and_assoc]
  rw [eq]
  exact ((isCompact_closedBall R ε).prod isCompact_Icc).inter_right closed

theorem Correlation.jet [NeZero p] (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (en:0≤ε) (es:ε≤1/2) (small:36*(p:ℝ)*ε≤κ/2)
    (ep:0<η) (m:ℕ):
    ∃H:ℝ,0≤H ∧ ∀u∈chartSet R η ε,∀i:Fin p,∀l:ℕ,l≤m →
      ‖iteratedFDeriv ℝ l (widthChart i) u‖≤H:=by
  have bound(i:Fin p)(l:ℕ):∃C:ℝ,∀u∈chartSet R η ε, ‖iteratedFDeriv ℝ l (widthChart i) u‖≤C:=by
    apply (chart_compact R η ε).exists_bound_of_continuousOn
    intro u hu
    have sm:ContDiffAt ℝ l (widthChart i) u:=
      ((cor.chart kp up en es small ep hu.2.1 hu.2.2 hu.1 i (m:=l+1) (by omega)).1).of_le
        (by exact_mod_cast Nat.le_succ l)
    exact (sm.iteratedFDeriv_right (m:=0) (i:=l) (by simp)).continuousAt.continuousWithinAt
  choose C h using bound
  let q:=fun i=>∑l∈Finset.range (m+1),max (C i l) 0
  have nn i:0≤q i:=Finset.sum_nonneg fun _ _=>le_max_right _ _
  refine ⟨∑i,q i,Finset.sum_nonneg (fun i _=>nn i),?_⟩
  intro u hu i l hl
  refine (h i l u hu).trans ((le_max_left (C i l) 0).trans ?_)
  exact (Finset.single_le_sum (f:=fun j=>max (C i j) 0)
    (fun _ _=>le_max_right ..) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans
      (Finset.single_le_sum (f:=q) (fun j _=>nn j) (Finset.mem_univ i))

#print axioms Correlation.jet

end SelfNormalized.TwoRunBounds
end
