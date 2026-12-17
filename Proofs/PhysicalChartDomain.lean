import PackedAnchorLocalization
import PackedReferenceContinuity
open MeasureTheory Real Set Finset Metric Filter
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir GaussianReference
open PolynomialBandShift (Frame)

theorem packed_gram_bound {p k}(F:Frame p k 4)(A:Mat p)(unit:∀i,(A*A.transpose) i i=1):
    ‖packedScatter F (A*A.transpose)‖≤sqrt k:=by
  have z:‖(fun i:Fin k=>packedScatter F (A*A.transpose:Entries p) i)‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    change |if hi:i∈Set.range (quadSlot F) then (A*A.transpose) hi.choose.1 hi.choose.2 else 0|≤1
    split_ifs <;> first | exact (gram_bounds A unit).2.1 _ _ | norm_num
  exact (sup_bounds _).2.trans ((mul_le_mul_of_nonneg_left z (sqrt_nonneg (k:ℝ))).trans_eq (mul_one _))

/-- An open chart containing a compact spectral/level class is valid on the
actual fitted state except for a sixth-moment probability price. The same
exception applies for every level in the compact class at the given parent. -/
theorem observed_chart_domain {p k}[NeZero p](F:Frame p k 4){D:ℝ}(dp:0<D){K:Set (Entries p×ℝ)}(kc:IsCompact K)
    {O:Set (EV k×(ℝ×ℝ))}(op:IsOpen O)(inside:packedCoefficientClass F K (1+sqrt k)⊆O):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    (∀ᵐy ∂(P:Measure (Vec p)),‖y‖≤D*sqrt n)→∀A:Mat p,A*A.transpose=correl P→∃Z:Set (Rows n p),
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤C*(1+M)/(n:ℝ)^2 ∧
    ∀x∉Z,∀a:ℝ,|a|≤1→(A*A.transpose,a)∈K→
    let h:=(sqrt (n:ℝ))⁻¹
    (fittedState F h x,h,a)∈O:=by
  have ⟨δ,ep,thick⟩:=(packed_coefficient_compact F kc _).exists_thickening_subset_open op inside
  obtain ⟨C,cp,use⟩:=packed_anchor_localization F ep dp
  refine ⟨C,cp,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (δ⁻¹^2)] with n nr
  intro _ P M mp std mom cap A fac
  obtain ⟨Z,cost,near⟩:=use n P mp std mom cap A fac
  refine ⟨Z,cost,?_⟩;intro x hx a a1 ac h
  have dg(i): (A*A.transpose) i i=1:=by rw [fac];exact (std i).2
  have b:‖(packedScatter F (A*A.transpose),(0:ℝ),a)‖≤1+sqrt k:=by
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_le_iff]
    exact ⟨(packed_gram_bound F A dg).trans (by linarith),by positivity,a1.trans (by linarith only [sqrt_nonneg (k:ℝ)])⟩
  have anchor:(packedScatter F (A*A.transpose),(0:ℝ),a)∈packedCoefficientClass F K (1+sqrt k):=
    ⟨mem_closedBall_zero_iff.mpr b,⟨(A*A.transpose,a),ac,by unfold packedChart anchorChart;rw [packed_anchor_gather]⟩⟩
  apply thick (Metric.mem_thickening_iff.mpr ⟨_,anchor,?_⟩)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have h0:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have hs:h<δ:=by
    have a':δ⁻¹<sqrt (n:ℝ):=(Real.lt_sqrt (inv_nonneg.mpr ep.le)).mpr nr
    exact (inv_lt_comm₀ (sqrt_pos.mpr np) ep).2 (by simpa using a')
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos h0,max_lt_iff]
  exact ⟨by simpa only [dist_eq_norm] using near x hx,hs,ep⟩

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.observed_chart_domain
