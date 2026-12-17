import OrdinaryFittedSpectrum
import CubicWords
import SelfNormalized.Section826ChartReady
import SelfNormalized.Section826TailMean
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
variable [NeZero p] {M κ U b ρ η D:ℝ}

theorem pop_correlation (P:RowLaw p) (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U):Correlation (correl P) κ U:=by
  refine ⟨?_,fun i=>(std i).2,?_,SelfNormalized.OrdinaryCLT.scatter_cov_spectrum P sp⟩
  · intro i j
    unfold correl; simp only [mul_comm]
  exact SelfNormalized.OrdinaryCLT.correlation_entry_le_one P std
    (SelfNormalized.RowCoefficient.cubicMomentBound P (by norm_num: (3:ℝ)≤6) hm)

theorem normalized_entry (x:Rows n p) (j k:Fin p):
    scatterEntry (normalizedRows x) j k = (∑i,x i j*x i k)/(n:ℝ):=by
  simp only [scatterEntry,normalizedRows,div_mul_div_comm,←sq,Real.sq_sqrt (Nat.cast_nonneg n),
    ←Finset.sum_div]

theorem scatter_close (P:RowLaw p) (hm:momentBound P 6 M) (dp:0<D):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n →
    (Measure.pi (fun _:Fin n=>(P:Measure (Fin p→ℝ)))).real
      {x|¬ ‖scatterEntry (normalizedRows x)-correl P‖≤D}≤ C/(n:ℝ)^2:=by
  let Y:=fun ij:Fin p×Fin p=>fun x:Fin p→ℝ=>x ij.1*x ij.2
  have ym(ij):Measurable (Y ij):=by unfold Y;fun_prop
  choose C cp h using fun ij:Fin p×Fin p=>mean_tail_third (ym ij)
    (product_L3 P hm ij.1 ij.2) dp
  refine ⟨∑ij,C ij,Finset.sum_pos (fun i _=>cp i) Finset.univ_nonempty,?_⟩
  intro n hn
  let A:=fun ij:Fin p×Fin p=>{x:Rows n p|D≤|(∑i,Y ij (x i))/(n:ℝ)-correl P ij.1 ij.2|}
  rw [Finset.sum_div]
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    (Finset.sum_le_sum (fun ij _=>h ij n hn)))
  intro x bad
  by_contra z
  apply bad
  apply (pi_norm_le_iff_of_nonneg dp.le).mpr
  intro i;apply (pi_norm_le_iff_of_nonneg dp.le).mpr
  intro j
  simp only [Pi.sub_apply,Real.norm_eq_abs,normalized_entry]
  exact (lt_of_not_ge (fun y=>z (mem_iUnion.mpr ⟨(i,j),y⟩))).le

#print axioms scatter_close
#print axioms pop_correlation

end SelfNormalized.TwoRunBounds
end
