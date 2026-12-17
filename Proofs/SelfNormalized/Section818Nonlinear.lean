import SelfNormalized.Section818ScatterCombined
import SelfNormalized.Section818LargeResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter

theorem radius_nonneg [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ) {s e:ℝ} (ep:0<e)
    (central:curve A s∈Icc e (1-e)):0≤s:=by
  have q:=ep.trans_le central.1
  rw [SelfNormalized.WildCube.curve_law] at q
  by_contra sn
  have empty:SelfNormalized.EmpiricalCube.cube (p:=p) s=∅:=by
    exact Set.eq_empty_iff_forall_not_mem.mpr fun x hx=>sn ((abs_nonneg _).trans (hx (0:Fin p)))
  rw [empty,measureReal_empty] at q
  exact lt_irrefl _ q

theorem nonlinear_CDF_crossing {η β u γ N:ℝ}
    (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8) (ln:0≤L) (nn:0≤N):
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, 0 ≤ t → |min s t-s| * (1+|s|) ≤ 1 → t ≤ L*√(logSize n p) →
      N * |wildCDF ν t (screen c x)-tangentCDF ν c x t| < FineStrip.boundary s x :=by
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn : 0 ≤ B := by
    obtain ⟨v,hv⟩ := w.2.1.exists
    exact (abs_nonneg _).trans hv
  obtain ⟨a,ap,gap⟩:=gap_of_density w.1
  have cu':c≤1:=by linarith
  obtain ⟨Q,qp,pr⟩:=good_mid (κ:=κ) (K:=U) h.moment cp cu'
  let z:=(1+scalarPrice Q L)*(N*(2*pen (colBound Q c) B L a))
  have zn:0≤z:=by
    have :=scalarPrice_nn Q L
    have :=pen_nonneg (colBound Q c) B L ap
    unfold z; positivity
  obtain ⟨C,cc,bd⟩:=cost_all h zn 1
  refine ⟨C+6,by positivity,?_⟩
  intro n p _ _ P A data fac s cent
  rw [←rate_squared]
  by_cases ru:rate n p ≤ 1
  · let X:={x:Rows n p|FineStrip.boundary s x≤allWidth n P A s z 1 x}
    let Y:={x:Rows n p|¬GoodMid P c Q x}
    have d:=Move.design data
    refine ⟨X∪Y,(measureReal_union_le ..).trans ((add_le_add (bd n p P A data fac s cent)
       (pr n p P d ru)).trans_eq (by rw [add_mul])),?_⟩
    intro x hx t tn near bound
    have g:GoodMid P c Q x:=by by_contra bad;exact hx (Or.inr bad)
    have out:allWidth n P A s z 1 x < FineStrip.boundary s x:=lt_of_not_ge (fun q=>hx (Or.inl q))
    exact (nonlinear_bound d fac wt gap ap bn cp cu' qp ln nn g ru
      (radius_nonneg A h.eta_pos cent) tn near bound).trans_lt out
  · refine ⟨Set.univ,measureReal_le_one.trans ?_,fun x hx=>False.elim (hx trivial)⟩
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (le_of_not_ge ru))

end OrdinaryWildThreeHalves.EvenFit
