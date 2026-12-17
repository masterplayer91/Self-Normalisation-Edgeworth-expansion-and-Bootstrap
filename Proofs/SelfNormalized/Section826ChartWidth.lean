import SelfNormalized.Section826ChartCompact
import SelfNormalized.Section826WeightMoving
import SelfNormalized.Section826ChartSlot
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

variable [NeZero p] {x:Rows n p}

theorem Correlation.local_width (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (hb:b∈Icc η (1-η))
    (near:‖scatterEntry (normalizedRows x)-R‖≤D)
    {t:ScatterSpace p} (ht:‖t‖≤3*D) (i:degreeSlots p 1) (m:ℕ):
    let u:=(scatterEntry (normalizedRows x),b)+slotMap p t
    u∈chartSet R η (4*D) ∧
    ContDiffAt ℝ m (widthChart ((linearEquiv p).symm i)) u ∧
    ContDiffAt ℝ m (fun y=>chartWidth x b y i) t ∧
    chartWidth x b t i=exactWidth x b t i ∧
    η/(16*(p:ℝ))≤chartWidth x b t i:=by
  intro u
  obtain ⟨sym,range⟩:=slot_near near ht b
  have eq:u.2=b:=show b+0=b from add_zero _
  have hc:u.2∈Icc η (1-η):=by rw [eq];exact hb
  have h:=cor.chart kp up (by positivity) ds small ep hc sym range
    ((linearEquiv p).symm i) (m:=m+1) (by omega)
  have sm:ContDiffAt ℝ m (widthChart ((linearEquiv p).symm i)) u:=
    h.1.of_le (by exact_mod_cast Nat.le_succ m : (↑m:WithTop ℕ∞)≤↑(m+1))
  have add:ContDiffAt ℝ m (fun y=>(scatterEntry (normalizedRows x),b)+slotMap p y) t:=
    contDiffAt_const.add (slotMap p).contDiff.contDiffAt
  have comp:ContDiffAt ℝ m (fun y=>chartWidth x b y i) t:=
    sm.comp (f:=fun y=>(scatterEntry (normalizedRows x),b)+slotMap p y) t add
  refine ⟨⟨range,hc,sym⟩,sm,comp,?_,h.2.2⟩
  have g:=h.2.1
  rw [eq] at g
  change widthChart _ u=_
  rw [show u=(u.1,b) by exact (Prod.ext rfl eq)]
  exact g

/-- A single cutoff works for every empirical scatter in the D-ball
and every central level. H does not depend on the sample or n. -/
theorem Correlation.width_control (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (m:ℕ):
    ∃(χ:ScatterSpace p→ℝ) (F:ℝ), 1≤F ∧ (∀t,χ t∈Icc (0:ℝ) 1) ∧
    ∀{n:ℕ} (x:Rows n p), ‖scatterEntry (normalizedRows x)-R‖≤D →
    ∀b∈Icc η (1-η),
      (∀t,(∀j l,|t (quadraticSlot j l)|<D) → χ t=1 ∧ chartWidth x b t=exactWidth x b t) ∧
      ∀s:ℝ, |s|≤1 → |s|≤η/(16*(p:ℝ)) →
      WidthControl m F (Metric.closedBall 0 (2*D)) (Metric.ball 0 (3*D))
        (fun t i=>chartWidth x b t i+s) χ:=by
  obtain ⟨χ,clip,one,zero,_,q⟩:=exists_scatter_cutoff p dp
  obtain ⟨sm,B,b1,cut⟩:=q m
  obtain ⟨Z,zn,jet⟩:=cor.jet kp up (by positivity) ds small ep m
  refine ⟨χ,max B (Z+1),b1.trans (le_max_left ..),clip,?_⟩
  intro n x near b hb
  have h:=fun {t:ScatterSpace p} (ht:‖t‖≤3*D) i j=>
    cor.local_width kp up dp ds small ep hb near ht i j
  constructor
  · intro t e
    have lt:=(quadraticSlot_lt_iff_norm t dp).mp e
    exact ⟨one t lt.le,funext fun i=>(h (by linarith:‖t‖≤3*D) i m).2.2.2.1⟩
  intro s hs hsmall
  have sz:∀t∈Metric.closedBall (0:ScatterSpace p) (2*D),‖t‖≤3*D:=by
    intro t ht;rw [Metric.mem_closedBall,dist_zero_right] at ht;linarith
  refine ⟨b1.trans (le_max_left ..),isCompact_closedBall _ _,Metric.isOpen_ball,
    Metric.closedBall_subset_ball (by linarith),?_,?_,sm.contDiffOn,?_,?_,?_⟩
  · intro t ht
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at ht
    exact zero t ht.le
  · intro t ht i
    have l:=(h (sz t ht) i m).2.2.2.2
    linarith only [l,hsmall,neg_le_abs s]
  · intro i t ht
    rw [Metric.mem_ball,dist_zero_right] at ht
    exact ((h ht.le i m).2.2.1.add (contDiffAt_const (c:=s))).contDiffWithinAt
  · intro t _ l le
    exact (cut t l le).trans (le_max_left ..)
  intro t ht i l le
  obtain ⟨mem,q₁,q₂,_⟩:=h (sz t ht) i l
  have lin:=affine_derivative_bound (slotMap p) (slot_norm p)
    (scatterEntry (normalizedRows x),b) t q₁
  refine (translate_derivative_bound q₂ hs).trans (le_trans ?_ (le_max_right B (Z+1)))
  exact add_le_add (lin.trans (jet _ mem _ l le)) le_rfl

#print axioms Correlation.width_control

end SelfNormalized.TwoRunBounds
end
