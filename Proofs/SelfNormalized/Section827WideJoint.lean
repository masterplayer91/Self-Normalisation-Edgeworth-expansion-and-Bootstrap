import SelfNormalized.Section827Wide
import SelfNormalized.Section827WideProduct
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



def jointProfile (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (x:Rows n p)
    (v:ℝ×ℝ) (z:RankPlane p):ℂ:=
   (χ z.2:ℂ)*w z.1*∏i,segmentProfile (z.1 i) (chartWidth x v.1 z.2 i+v.2)

def jetZone (p:ℕ) (D η:ℝ):Set (ShiftSpace p):=
  Metric.ball 0 (3*D) ×ˢ (Ioo (η/2) (1-η/2) ×ˢ univ)
theorem jetZone_open (p:ℕ) (D η:ℝ):IsOpen (jetZone p D η):=
  Metric.isOpen_ball.prod (isOpen_Ioo.prod isOpen_univ)
theorem jetZone_mem (dp:0<D) (ep:0<η) {t:ScatterSpace p} (ht:t∈Metric.closedBall 0 (2*D))
    {v:ℝ×ℝ} (hv:v∈jetArea p η): (t,v)∈jetZone p D η:=by
  refine ⟨?_,⟨?_,?_⟩,mem_univ _⟩
  · exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ht).trans_lt (by linarith))
  · exact (half_lt_self ep).trans_le hv.1.1
  · exact hv.1.2.trans_lt (by linarith)

theorem Correlation.joint_shift (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2) (ep:0<η)
    (near:‖scatterEntry (normalizedRows x)-R‖≤D)
    (y:ShiftSpace p) (hy:y∈jetZone p D η) (i:degreeSlots p 1) (m:ℕ):
    let z:=shiftBase x+shiftMap p y
    z.1∈chartSet R (η/2) (4*D) ∧
    ContDiffAt ℝ m (wideChart ((linearEquiv p).symm i)) z:=by
  have l:‖y.1‖≤3*D:=by simpa using (Metric.mem_ball.mp hy.1).le
  obtain ⟨mem,sm,_⟩:=cor.local_width kp up dp ds small (half_pos ep)
    (b:=y.2.1) ⟨hy.2.1.1.le,hy.2.1.2.le⟩ near l i m
  dsimp only
  rw [shift_eq]
  exact ⟨mem,(sm.comp (f:=Prod.fst) (((scatterEntry (normalizedRows x),y.2.1)+slotMap p y.1),y.2.2) contDiffAt_fst).add contDiffAt_snd⟩

theorem Correlation.joint_profile (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (eu:η≤1/2) {F:ℝ} (fo:1≤F) (m:ℕ):
    ∃Z:ℝ,0≤Z ∧ ∀{n:ℕ} (x:Rows n p),‖scatterEntry (normalizedRows x)-R‖≤D →
    ∀(w:NumSpace p→ℂ), (∀s,‖w s‖≤1) → ∀s:NumSpace p,
    ∀t∈Metric.closedBall (0:ScatterSpace p) (2*D),∀v∈jetArea p η,
    ∀χ:ScatterSpace p→ℝ,
    WidthControl m F (Metric.closedBall 0 (2*D)) (Metric.ball 0 (3*D))
        (fun t i=>chartWidth x v.1 t i+v.2) χ →
    let h:=fun y:ShiftSpace p=>jointProfile w χ x y.2 (s,y.1)
    ContDiffAt ℝ m h (t,v) ∧ ∀ j:ℕ,j≤m→‖iteratedFDeriv ℝ j h (t,v)‖≤Z*(1+‖s‖)^j:=by
  obtain ⟨G,gn,bd⟩:=cor.wideJet kp up (by positivity) ds small (half_pos ep) m
  have one:=fo.trans (le_max_left F G)
  refine ⟨movingCost p m (max F G),movingCost_nn _ _ one,?_⟩
  intro n x near w wb s t ht v hv χ wid h
  have op:=jetZone_open p D η
  have mem:=jetZone_mem dp ep ht hv
  have jr:=cor.joint_shift kp up dp ds small ep near
  suffices j:JetBound (jetZone p D η) (t,v) m (1+‖s‖) (movingCost p m (max F G)) h from
    ⟨j.1.contDiffAt (op.mem_nhds mem),j.2⟩
  apply wide_product (ψ:=fun (y:ShiftSpace p) i=>chartWidth x y.2.1 y.1 i+y.2.2)
    (χ:=fun y=>χ y.1) op mem one _ _ _ _ wb s
  · exact wid.cutoff.comp contDiffOn_fst (fun y hy=>hy.1)
  · intro i
    rw [shift_eval]
    intro y hy
    exact (((jr y hy i m).2).comp y (contDiffAt_const.add
      (shiftMap p).contDiff.contDiffAt)).contDiffWithinAt
  · intro j hj
    let A:=ContinuousLinearMap.fst ℝ (ScatterSpace p) (ℝ×ℝ)
    have an:‖A‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun y=>by rw [one_mul];exact norm_fst_le y)
    have sm:ContDiffAt ℝ j χ (0+A (t,v)):=by
      rw [zero_add]
      exact (wid.cutoff.contDiffAt (wid.opened.mem_nhds (wid.sub ht))).of_le (by exact_mod_cast hj)
    have q:=affine_derivative_bound A an 0 (t,v) sm
    simp only [zero_add] at q
    exact q.trans ((wid.cutBound t ht j hj).trans (le_max_left _ _))
  · intro i j hj
    rw [shift_eval]
    obtain ⟨mem',sm⟩:=jr (t,v) mem i j
    refine (affine_derivative_bound _ (shift_norm p) _ _ sm).trans ((bd _
      ⟨mem',?_⟩ _ j hj).trans (le_max_right _ _))
    rw [shift_eq]
    exact abs_le.mp (jetArea_abs ep eu hv)

#print axioms Correlation.joint_profile

end SelfNormalized.TwoRunBounds
end
