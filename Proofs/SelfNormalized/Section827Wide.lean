import SelfNormalized.Section826ChartReady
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

variable [NeZero p] {x:Rows n p} {C L:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


abbrev ShiftSpace (p:ℕ):=ScatterSpace p × (ℝ×ℝ)
def shiftMap (p:ℕ):ShiftSpace p→L[ℝ] (Entries p×ℝ)×ℝ:=
  LinearMap.toContinuousLinearMap
    { toFun:=fun y=>(((slotMap p y.1).1,y.2.1),y.2.2)
      map_add':=by intro x y;ext <;>simp
      map_smul':=by intro r x;ext <;>simp }
theorem shift_norm (p:ℕ):‖shiftMap p‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul,Prod.norm_def,Prod.norm_def]
  refine max_le (max_le ?_ ?_) ?_
  · exact (norm_fst_le (slotMap p y.1)).trans (((slotMap p).le_opNorm y.1).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (slot_norm p)).trans (norm_fst_le y)))
  · exact (norm_fst_le y.2).trans (norm_snd_le y)
  · exact (norm_snd_le y.2).trans (norm_snd_le y)

def wideChart (i:Fin p) (z:(Entries p×ℝ)×ℝ):=widthChart i z.1+z.2
def shiftBase (x:Rows n p): (Entries p×ℝ)×ℝ:=((scatterEntry (normalizedRows x),0),0)
theorem shift_eq (x:Rows n p) (y:ShiftSpace p):
    shiftBase x+shiftMap p y=(((scatterEntry (normalizedRows x),y.2.1)+slotMap p y.1),y.2.2):=by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change 0+y.2.1=y.2.1+0
    simp
  · exact zero_add _

theorem shift_eval (x:Rows n p) (i:degreeSlots p 1):
    (fun y:ShiftSpace p=>chartWidth x y.2.1 y.1 i + y.2.2)=
    fun y=>wideChart ((linearEquiv p).symm i) (shiftBase x+shiftMap p y):=by
  funext y;rw [shift_eq];rfl
theorem Correlation.wideJet (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (en:0≤ε) (es:ε≤1/2) (small:36*(p:ℝ)*ε≤κ/2)
    (ep:0<η) (m:ℕ):
    ∃H:ℝ,0≤H ∧ ∀u∈(chartSet R η ε) ×ˢ Icc (-1:ℝ) 1,∀i:Fin p,∀l:ℕ,l≤m →
      ‖iteratedFDeriv ℝ l (wideChart i) u‖≤H:=by
  have bound(i:Fin p)(l:ℕ):∃C:ℝ,∀u∈(chartSet R η ε) ×ˢ Icc (-1:ℝ) 1, ‖iteratedFDeriv ℝ l (wideChart i) u‖≤C:=by
    apply ((chart_compact R η ε).prod isCompact_Icc).exists_bound_of_continuousOn
    intro u hu
    have sh:ContDiffAt ℝ l (widthChart i) u.1:=
      ((cor.chart kp up en es small ep hu.1.2.1 hu.1.2.2 hu.1.1 i (m:=l+1) (by omega)).1).of_le
        (by exact_mod_cast Nat.le_succ l)
    have sm:ContDiffAt ℝ l (wideChart i) u:=(sh.comp u contDiffAt_fst).add contDiffAt_snd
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

#print axioms Correlation.wideJet

end SelfNormalized.TwoRunBounds
end
