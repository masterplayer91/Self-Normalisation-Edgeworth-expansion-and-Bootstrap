import SelfNormalized.Section840SignedTransfer
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open EvenFit.Signed
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} {Y:Vec p→ℝ} {g:ℝ} {I:Fin k→Fin p}
set_option maxHeartbeats 6000000

open Base (sample)
theorem has_factor (law:dataClass P M κ K) (kp:0<κ):
    ∃ F:Matrix (Fin p) (Fin p) ℝ,∀i j,(∑l,F i l*F j l)=correl P i j:=by
  let I:Fin p ↪ Fin p:=Function.Embedding.refl _
  let R:=blockPopulation P I
  have pd:R.PosDef:=block_positive P law kp I
  let S:=pd.posSemidef.sqrt
  have sy:S.transpose=S:=pd.posSemidef.posSemidef_sqrt.1
  have ss:S*S=R:=pd.posSemidef.sqrt_mul_self
  refine ⟨S,fun i j=>?_⟩
  change (S*S.transpose) i j=R i j
  rw [sy,ss]

variable [NeZero p]
theorem measurable_maximum : Measurable (fun x:Rows n p=>maximum .upper x):=by
  apply measurable_of_Iio
  intro u
  have h(j:Fin p):Measurable (fun x:Rows n p=>component x j):=by
    unfold component columnNorm
    fun_prop
  have e:(fun x:Rows n p=>maximum .upper x) ⁻¹' Set.Iio u=
      ⋂j:Fin p,{x:Rows n p|component x j<u}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_iInter,Set.mem_setOf_eq,maximum,
      Finset.sup'_lt_iff,mem_univ,forall_true_left,coordScore]
  rw [e]
  exact MeasurableSet.iInter fun j=>measurableSet_lt (h j) measurable_const

theorem measurable_draw : Measurable (fun y:Rows n p × Vec n=>draw y.1 y.2):=by
  unfold draw weighted centered
  fun_prop

theorem first_meas (ν:ProbabilityMeasure ℝ) (s:ℝ):
    Measurable (fun x:Rows n p=>first ν x s):=by
  have m:=measurableSet_le (measurable_maximum.comp (measurable_draw (n:=n) (p:=p)))
    (measurable_const (a:=s))
  exact (measurable_measure_prodMk_left (ν:=sample ν n) m).ennreal_toReal

theorem cutoff_meas (ν:ProbabilityMeasure ℝ) {b:Rows n p→ℝ} (mb:Measurable b)
    (bp:∀x,0<b x) (bu:∀x,b x≤1):
    Measurable (fun x=>cutoff (wild ν) .upper x (b x)):=by
  apply measurable_of_Iio
  intro t
  have e:(fun x=>cutoff (wild ν) .upper x (b x)) ⁻¹' Set.Iio t=
      ⋃q:ℚ,{x| (q:ℝ)<t ∧ b x≤first ν x q}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_iUnion,Set.mem_setOf_eq]
    obtain ⟨ne,lb⟩:=cuts ν x (bp x) (bu x)
    change sInf {s|b x≤first ν x s}<t ↔ _
    constructor
    · intro h
      obtain ⟨s,hs,st⟩:=exists_lt_of_csInf_lt ne h
      obtain ⟨q,sq,qt⟩:=exists_rat_btwn st
      exact ⟨q,qt,le_trans hs (first_mono ν x sq.le)⟩
    · rintro ⟨q,qt,h⟩
      exact (csInf_le lb (show (q:ℝ)∈{s|b x≤first ν x s} from h)).trans_lt qt
  rw [e]
  apply MeasurableSet.iUnion
  intro q
  by_cases e:(q:ℝ)<t
  · simpa only [e,true_and] using measurableSet_le mb (first_meas ν q)
  · simp [e]

theorem outer_meas (ν:ProbabilityMeasure ℝ) {b:ℝ} (bp:0<b) (bu:b≤1):
    Measurable (fun x:Rows n p=>again ν x b):=by
  have h:=cutoff_meas (n:=n) (p:=p) ν (measurable_const (a:=b)) (fun _=>bp) (fun _=>bu)
  have m:=(measurable_draw (n:=n) (p:=p)) (measurableSet_le measurable_maximum h)
  exact (measurable_measure_prodMk_left (ν:=sample ν n) m).ennreal_toReal

theorem again_increasing (ν:ProbabilityMeasure ℝ) (x:Rows n p) {b c:ℝ}
    (bp:0<b) (bc:b≤c) (cu:c≤1): again ν x b≤again ν x c:=by
  apply measureReal_mono (μ:=sample ν n)
  intro w hw
  let y:=draw x w
  change maximum .upper y≤sInf {s|c≤first ν y s}
  change maximum .upper y≤sInf {s|b≤first ν y s} at hw
  exact hw.trans (le_csInf (cuts ν y (bp.trans_le bc) cu).1 (fun s hs=>
    csInf_le (cuts ν y bp (bc.trans cu)).2 (bc.trans hs)))


def admissible (ν:ProbabilityMeasure ℝ) (x:Rows n p) (η a:ℝ):Set ℝ:=
  {b∈Set.Icc (η/2) (1-η/2)| a≤again ν x b}

theorem level_range (ν:ProbabilityMeasure ℝ) (x:Rows n p) (eu:η≤1) (a:ℝ):
    calibratedLevel (wild ν) .upper x η a∈Set.Icc (η/2) (1-η/2):=by
  classical
  unfold calibratedLevel
  dsimp
  split
  · rename_i ne
    refine ⟨le_csInf ne (fun _ e=>e.1.1),?_⟩
    obtain ⟨b,h⟩:=ne
    exact (csInf_le (show BddBelow (admissible ν x η a) from ⟨η/2,fun _ e=>e.1.1⟩) h).trans h.1.2
  · exact ⟨by linarith,le_rfl⟩

theorem level_meas (ν:ProbabilityMeasure ℝ) (ep:0<η) (eu:η≤1) (a:ℝ):
    Measurable (fun x:Rows n p=>calibratedLevel (wild ν) .upper x η a):=by
  classical
  apply measurable_of_Iio
  intro t
  let L:=fun x:Rows n p=>calibratedLevel (wild ν) .upper x η a
  by_cases tt:1-η/2<t
  · have h:L ⁻¹' Set.Iio t=Set.univ:=Set.eq_univ_of_forall fun x=>
      (level_range ν x eu a).2.trans_lt tt
    exact h.symm ▸ MeasurableSet.univ
  have hi:=le_of_not_gt tt
  have e:L ⁻¹' Set.Iio t=⋃q:ℚ,{x:Rows n p|η/2≤(q:ℝ) ∧ (q:ℝ)<t ∧ a≤again ν x q}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_iUnion,Set.mem_setOf_eq]
    let S:=admissible ν x η a
    have hL:L x=if S.Nonempty then sInf S else 1-η/2:=by rfl
    have lb:BddBelow S:=⟨η/2,fun _ h=>h.1.1⟩
    rw [hL]
    constructor
    · intro ht
      have ne:S.Nonempty:=by by_contra he;rw [if_neg he] at ht;exact tt ht
      rw [if_pos ne] at ht
      obtain ⟨b,hb,bt⟩:=exists_lt_of_csInf_lt ne ht
      obtain ⟨q,bq,qt⟩:=exists_rat_btwn bt
      exact ⟨q,hb.1.1.trans bq.le,qt,hb.2.trans (again_increasing ν x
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
      exact measurableSet_le measurable_const (outer_meas ν ((half_pos ep).trans_le ql) (by linarith))
    · simp [qu]
  · simp [ql]

theorem coverage_meas (ν:ProbabilityMeasure ℝ) (ep:0<η) (eu:η≤1) (a:ℝ):
    MeasurableSet {x:Rows n p|wildDouble ν .upper x η a}:=by
  exact measurableSet_le measurable_maximum (cutoff_meas ν (level_meas ν ep eu a)
    (fun x=>(half_pos ep).trans_le (level_range ν x eu a).1)
    (fun x=>(level_range ν x eu a).2.trans (by linarith)))

#print axioms coverage_meas
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
