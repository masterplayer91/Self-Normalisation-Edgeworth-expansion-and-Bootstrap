import HD44.InverseSecant
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

/-- This auxiliary avoidance probability uses the observed columns also
when some columns vanish. The experiment's cubeRank is unchanged. -/
def rawCube (Y : Rows n p) (u : ℝ) :=
  (stdPi (Fin n)).real {z | ∀ j, |linCol Y j z| ≤ u}

theorem sparse_raw (Y : Rows n p) (u : ℝ) :
    sparse Y u = rawCube Y u - missed Y u (order n p) := by
  let k := order n p
  have odd := odd_order n p
  unfold sparse
  let w := patterns (stdPi (Fin n)) (mask Y u)
  have eq : joint w = hits Y u := by
    funext J
    unfold w
    rw [patterns_joint _ _ (mask_meas Y u)]
    unfold hits
    congr 1
    ext z
    simp [Finset.subset_iff,mask]
  have av : avoid w univ = rawCube Y u := by
    unfold w
    rw [patterns_avoid _ _ (mask_meas Y u)]
    unfold rawCube
    change (stdPi (Fin n)).real _ = (stdPi (Fin n)).real {z | ∀ j, |linCol Y j z| ≤ u}
    congr 1
    ext z
    simp [mask,filter_eq_empty_iff]
  have e (m : ℕ) : partialSum (joint w) univ m =
      avoid w univ + (-1 : ℝ)^m * remMass w univ m := by
    induction m with
    | zero => simp [partialSum,rem_init]
    | succ m ih =>
      unfold partialSum at ih ⊢
      rw [sum_range_succ,ih,←rem_add,pow_succ]
      ring
  rw [←eq,e,av,odd.neg_one_pow,neg_one_mul,sub_eq_add_neg]
  rfl


theorem sparse_monotone (Y : Rows n p) : Monotone (sparse Y) := by
  intro s t st
  rw [sparse_raw,sparse_raw]
  exact sub_le_sub (measureReal_mono fun z hz j => (hz j).trans st) (missed_anti _ st _)

theorem no_positive_tie (Y : Rows n p) (up : 0 < u) :
    ∀ᵐ z ∂(stdPi (Fin n)), ∀ j, |linCol Y j z| ≠ u := by
  apply ae_all_iff.mpr
  intro j
  by_cases nz : columnNorm Y j = 0
  · simp [linCol,nz,ne_of_lt up]
  have m : Measurable (linCol Y j) := by unfold linCol;fun_prop
  have zero (v : ℝ) : ∀ᵐ z ∂(stdPi (Fin n)), linCol Y j z ≠ v := by
    have e : ∀ᵐ x ∂(stdPi (Fin n)).map (linCol Y j), x ≠ v := by
      rw [col_law Y j nz,ae_iff];simp
      exact gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero (measure_singleton v)
    exact (ae_map_iff (p:=fun x : ℝ => x ≠ v) m.aemeasurable (measurableSet_singleton v).compl).mp e
  filter_upwards [zero u,zero (-u)] with z hz hn
  rcases le_total 0 (linCol Y j z) with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]; exact fun he => hn (neg_eq_iff_eq_neg.mp he)

theorem hits_positive (Y : Rows n p) (up : 0 < u) (I : Finset (Fin p)) :
    ContinuousAt (fun u => hits Y u I) u := by
  let D := fun u => {z | ∀ j ∈ I, u < |linCol Y j z|}
  have dm (u) : MeasurableSet (D u) := by
    unfold D; simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((show Measurable (linCol Y j) by unfold linCol; fun_prop).abs)
  have eq (u) : hits Y u I =
      ∫ z,(D u).indicator (fun _ => (1:ℝ)) z ∂(stdPi (Fin n)) := by
    rw [integral_indicator_const _ (dm u),smul_eq_mul,mul_one];rfl
  simp_rw [eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun v => (measurable_const.indicator (dm v)).aestronglyMeasurable
  · apply Eventually.of_forall; intro v; apply Eventually.of_forall; intro z
    by_cases hz : z ∈ D v <;> simp [hz]
  · exact integrable_const _
  · filter_upwards [no_positive_tie Y up] with z hz
    have stab : ∀ᶠ v in 𝓝 u, ∀ j, (v < |linCol Y j z| ↔ u < |linCol Y j z|) := by
      apply eventually_all.mpr
      intro j
      rcases lt_or_gt_of_ne (hz j) with h|h
      · filter_upwards [lt_mem_nhds h] with v hv
        exact iff_of_false (not_lt.mpr hv.le) (not_lt.mpr h.le)
      · filter_upwards [gt_mem_nhds h] with v hv
        exact iff_of_true hv h
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [stab] with v hv
    have he : z ∈ D v ↔ z ∈ D u := by simp only [D,Set.mem_setOf_eq,hv]
    by_cases hu : z ∈ D u <;> simp [he,hu]


theorem sparse_positive (Y : Rows n p) (up : 0 < u) : ContinuousAt (sparse Y) u := by
  unfold ContinuousAt sparse partialSum layer
  exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul
    (tendsto_finset_sum _ fun I _ => hits_positive Y up I)

def overCut (Y : Rows n p) (q a : ℝ) :=
  univ.filter fun j => (crosses n Y q a).Nonempty ∧ cut n Y q a < |component Y j|

theorem strict_crossing (Y : Rows n p) (qp : 0 < q) (s a : ℝ) :
    q < s ∧ a < sparse Y (max q s) ↔
      (crosses n Y q a).Nonempty ∧ cut n Y q a < s := by
  have hb : BddBelow (crosses n Y q a) := ⟨_,crosses_lower _ _ _ _⟩
  constructor
  · rintro ⟨qs,h⟩
    rw [max_eq_right qs.le] at h
    have e := (sparse_positive Y (qp.trans qs)).eventually (lt_mem_nhds h)
    obtain ⟨l,u,⟨ls,su⟩,i⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
    obtain ⟨r,lo,hi⟩ := exists_rat_btwn (max_lt qs ls)
    have hr : (r:ℝ) ∈ crosses n Y q a :=
      ⟨r,rfl,(max_lt_iff.mp lo).1,i ⟨(max_lt_iff.mp lo).2,hi.trans su⟩⟩
    exact ⟨⟨r,hr⟩,lt_of_le_of_lt (csInf_le hb hr) hi⟩
  rintro ⟨ex,sub⟩
  obtain ⟨v,⟨r,rfl,qr,h⟩,rs⟩ := exists_lt_of_csInf_lt ex sub
  exact ⟨qr.trans rs,lt_of_lt_of_le h
    (sparse_monotone Y (rs.le.trans (le_max_right _ _)))⟩

/-- Exact for any design and level, including degenerate samples. -/
theorem flags_as_cut (Y : Rows n p) (qp : 0 < q) (a : ℝ) :
    flags Y q a = overCut Y q a := by
  ext j
  simp only [flags,overCut,mem_filter,strict_crossing Y qp]

theorem Control.flags_eq (h : Control Y q η T δ) (pa : padded η a) :
    flags Y q a = univ.filter fun j => cut n Y q a < |component Y j| := by
  ext j
  simp only [flags,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨l,u⟩
    rw [max_eq_right l.le] at u
    exact (h.cut_lt pa l.le).mpr u
  · intro l
    have r := (h.cut_spec pa).1.trans_lt l
    exact ⟨r,by rw [max_eq_right r.le];exact (h.cut_lt pa r.le).mp l⟩

end SparseRank
end Counts
end HD44.Six
