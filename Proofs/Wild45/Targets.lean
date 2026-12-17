import Wild45.Base
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}

variable [NeZero p] (T:Target)
def firstT (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) :=
  wild ν x {y | maximum T y ≤ t}

def againT (ν : ProbabilityMeasure ℝ) (x : Rows n p) :=
  outerCoverage (wild ν) T x

theorem scoreBoundT (x : Rows n p) : |maximum T x| ≤ (n:ℝ) := by
  have v (j : Fin p) : |component x j| ≤ (n:ℝ) := by
    unfold component
    have nn : 0 ≤ columnNorm x j := Real.sqrt_nonneg _
    by_cases a : columnNorm x j = 0
    · simp [a]
    rw [abs_div,abs_of_nonneg nn,div_le_iff₀ (lt_of_le_of_ne nn (Ne.symm a))]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have sm (i : Fin n) : |x i j| ≤ columnNorm x j := by
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (single_le_sum (f:=fun l => x l j ^ 2)
        (fun l _ => sq_nonneg _) (mem_univ i))
    exact (sum_le_sum (fun i (_:i∈univ) => sm i)).trans_eq (by simp)
  obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p))
    (fun j => coordScore T (component x j))
  unfold maximum
  rw [h]
  cases T with
  | upper => exact v j
  | absolute => simpa only [coordScore,abs_abs] using v j

theorem first_mono (ν : ProbabilityMeasure ℝ) (x : Rows n p) : Monotone (firstT T ν x) := by
  intro t u tu
  exact measureReal_mono (μ:=sample ν n) (show
    {w | maximum T (draw x w) ≤ t} ⊆ {w | maximum T (draw x w) ≤ u}
    from fun w h => le_trans h tu)

theorem cutsT (ν : ProbabilityMeasure ℝ) (x : Rows n p) {b : ℝ} (bp : 0 < b) (bu : b ≤ 1) :
    {t | b ≤ firstT T ν x t}.Nonempty ∧ BddBelow {t | b ≤ firstT T ν x t} := by
  constructor
  · refine ⟨(n:ℝ),?_⟩
    have eq : {w | maximum T (draw x w) ≤ (n:ℝ)} = Set.univ :=
      Set.eq_univ_of_forall fun w => (abs_le.mp (scoreBoundT T (draw x w))).2
    change b ≤ (sample ν n).real {w | maximum T (draw x w) ≤ (n:ℝ)}
    rwa [eq,measureReal_univ_eq_one]
  · refine ⟨-(n:ℝ),fun t h => ?_⟩
    apply le_of_not_gt
    intro y
    have eq : {w | maximum T (draw x w) ≤ t} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      exact not_le.mpr (lt_of_lt_of_le y (abs_le.mp (scoreBoundT T (draw x w))).1)
    change b ≤ (sample ν n).real {w | maximum T (draw x w) ≤ t} at h
    rw [eq,measureReal_empty] at h
    exact (not_lt.mpr h) bp


theorem measurable_maximum : Measurable (fun x:Rows n p=>maximum T x):=by
  apply measurable_of_Iio
  intro u
  have h(j:Fin p):Measurable (fun x:Rows n p=>coordScore T (component x j)):=by
    unfold component columnNorm
    cases T <;> simp only [coordScore] <;> fun_prop
  have e:(fun x:Rows n p=>maximum T x) ⁻¹' Set.Iio u=
      ⋂j:Fin p,{x:Rows n p|coordScore T (component x j)<u}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_iInter,Set.mem_setOf_eq,maximum,
      Finset.sup'_lt_iff,mem_univ,forall_true_left]
  rw [e]
  exact MeasurableSet.iInter fun j=>measurableSet_lt (h j) measurable_const


theorem first_meas (ν:ProbabilityMeasure ℝ) (s:ℝ):
    Measurable (fun x:Rows n p=>firstT T ν x s):=by
  have m:=measurableSet_le ((measurable_maximum T).comp (Control.measurable_draw (n:=n) (p:=p)))
    (measurable_const (a:=s))
  exact (measurable_measure_prodMk_left (ν:=sample ν n) m).ennreal_toReal

theorem cutoff_meas (ν:ProbabilityMeasure ℝ) {b:Rows n p→ℝ} (mb:Measurable b)
    (bp:∀x,0<b x) (bu:∀x,b x≤1):
    Measurable (fun x=>cutoff (wild ν) T x (b x)):=by
  apply measurable_of_Iio
  intro t
  have e:(fun x=>cutoff (wild ν) T x (b x)) ⁻¹' Set.Iio t=
      ⋃q:ℚ,{x| (q:ℝ)<t ∧ b x≤firstT T ν x q}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_iUnion,Set.mem_setOf_eq]
    obtain ⟨ne,lb⟩:=cutsT T ν x (bp x) (bu x)
    change sInf {s|b x≤firstT T ν x s}<t ↔ _
    constructor
    · intro h
      obtain ⟨s,hs,st⟩:=exists_lt_of_csInf_lt ne h
      obtain ⟨q,sq,qt⟩:=exists_rat_btwn st
      exact ⟨q,qt,le_trans hs (first_mono T ν x sq.le)⟩
    · rintro ⟨q,qt,h⟩
      exact (csInf_le lb (show (q:ℝ)∈{s|b x≤firstT T ν x s} from h)).trans_lt qt
  rw [e]
  apply MeasurableSet.iUnion
  intro q
  by_cases e:(q:ℝ)<t
  · simpa only [e,true_and] using measurableSet_le mb (first_meas T ν q)
  · simp [e]

theorem outer_meas (ν:ProbabilityMeasure ℝ) {b:ℝ} (bp:0<b) (bu:b≤1):
    Measurable (fun x:Rows n p=>againT T ν x b):=by
  have h:=cutoff_meas (n:=n) (p:=p) T ν (measurable_const (a:=b)) (fun _=>bp) (fun _=>bu)
  have m:=(Control.measurable_draw (n:=n) (p:=p)) (measurableSet_le (measurable_maximum T) h)
  exact (measurable_measure_prodMk_left (ν:=sample ν n) m).ennreal_toReal

theorem again_increasing (ν:ProbabilityMeasure ℝ) (x:Rows n p) {b c:ℝ}
    (bp:0<b) (bc:b≤c) (cu:c≤1): againT T ν x b≤againT T ν x c:=by
  apply measureReal_mono (μ:=sample ν n)
  intro w hw
  let y:=draw x w
  change maximum T y≤sInf {s|c≤firstT T ν y s}
  change maximum T y≤sInf {s|b≤firstT T ν y s} at hw
  exact hw.trans (le_csInf (cutsT T ν y (bp.trans_le bc) cu).1 (fun s hs=>
    csInf_le (cutsT T ν y bp (bc.trans cu)).2 (bc.trans hs)))


def admissibleT (ν:ProbabilityMeasure ℝ) (x:Rows n p) (η a:ℝ):Set ℝ:=
  {b∈Set.Icc (η/2) (1-η/2)| a≤againT T ν x b}

theorem level_range (ν:ProbabilityMeasure ℝ) (x:Rows n p) (eu:η≤1) (a:ℝ):
    calibratedLevel (wild ν) T x η a∈Set.Icc (η/2) (1-η/2):=by
  classical
  unfold calibratedLevel
  dsimp
  split
  · rename_i ne
    refine ⟨le_csInf ne (fun _ e=>e.1.1),?_⟩
    obtain ⟨b,h⟩:=ne
    exact (csInf_le (show BddBelow (admissibleT T ν x η a) from ⟨η/2,fun _ e=>e.1.1⟩) h).trans h.1.2
  · exact ⟨by linarith,le_rfl⟩

theorem level_meas (ν:ProbabilityMeasure ℝ) (ep:0<η) (eu:η≤1) (a:ℝ):
    Measurable (fun x:Rows n p=>calibratedLevel (wild ν) T x η a):=by
  classical
  apply measurable_of_Iio
  intro t
  let L:=fun x:Rows n p=>calibratedLevel (wild ν) T x η a
  by_cases tt:1-η/2<t
  · have h:L ⁻¹' Set.Iio t=Set.univ:=Set.eq_univ_of_forall fun x=>
      (level_range T ν x eu a).2.trans_lt tt
    exact h.symm ▸ MeasurableSet.univ
  have hi:=le_of_not_gt tt
  have e:L ⁻¹' Set.Iio t=⋃q:ℚ,{x:Rows n p|η/2≤(q:ℝ) ∧ (q:ℝ)<t ∧ a≤againT T ν x q}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_iUnion,Set.mem_setOf_eq]
    let S:=admissibleT T ν x η a
    have hL:L x=if S.Nonempty then sInf S else 1-η/2:=by rfl
    have lb:BddBelow S:=⟨η/2,fun _ h=>h.1.1⟩
    rw [hL]
    constructor
    · intro ht
      have ne:S.Nonempty:=by by_contra he;rw [if_neg he] at ht;exact tt ht
      rw [if_pos ne] at ht
      obtain ⟨b,hb,bt⟩:=exists_lt_of_csInf_lt ne ht
      obtain ⟨q,bq,qt⟩:=exists_rat_btwn bt
      exact ⟨q,hb.1.1.trans bq.le,qt,hb.2.trans (again_increasing T ν x
        ((half_pos ep).trans_le hb.1.1) bq.le (by linarith))⟩
    · rintro ⟨q,hq,qt,ha⟩
      have mem:(q:ℝ)∈S:=⟨⟨hq,qt.le.trans hi⟩,ha⟩
      rw [if_pos (show S.Nonempty from ⟨_,mem⟩)]
      exact (csInf_le lb mem).trans_lt qt
  change MeasurableSet (L ⁻¹' Set.Iio t)
  rw [e]
  apply MeasurableSet.iUnion
  intro q
  by_cases ql:η/2≤(q:ℝ)
  · by_cases qu:(q:ℝ)<t
    · simp only [ql,qu,true_and]
      exact measurableSet_le measurable_const (outer_meas T ν ((half_pos ep).trans_le ql) (by linarith))
    · simp [qu]
  · simp [ql]

theorem coverage_meas (ν:ProbabilityMeasure ℝ) (ep:0<η) (eu:η≤1) (a:ℝ):
    MeasurableSet {x:Rows n p|wildDouble ν T x η a}:=by
  exact measurableSet_le (measurable_maximum T) (cutoff_meas T ν (level_meas T ν ep eu a)
    (fun x=>(half_pos ep).trans_le (level_range T ν x eu a).1)
    (fun x=>(level_range T ν x eu a).2.trans (by linarith)))


end Wild45
#print axioms Wild45.coverage_meas
