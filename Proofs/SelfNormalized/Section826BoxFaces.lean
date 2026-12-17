import SelfNormalized.Section826BoxSlots
import SelfNormalized.Section826WeightApprox
import SelfNormalized.Section826BoxKernel
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

variable {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {T b D B v:ℝ}
    {χ:ScatterSpace p→ℝ} {l r:ScatterSpace p→NumSpace p}
    {x:Rows n p} {z:RankPlane p}

/-- Sufficient separation of the inner and outer rectangles at the
observed scatter. No distinction between hits and boundary ties is needed. -/
def FaceGap (x:Rows n p) (b:ℝ) (l r:ScatterSpace p→NumSpace p)
    (z:RankPlane p):Prop:=
  ∀j,l z.2 (linearSlot j)+1/(n:ℝ)^2 ≤ movingWidth (planeScatter x z) b j ∧
    movingWidth (planeScatter x z) b j+1/(n:ℝ)^2 ≤ r z.2 (linearSlot j)

theorem num_close (u y:NumSpace p) (h:‖y-u‖<1/(n:ℝ)^2) (j:Fin p):
    |y (linearSlot j)-u (linearSlot j)|<1/(n:ℝ)^2:=by
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using
    (norm_le_pi_norm (y-u) (linearSlot j)).trans_lt h

theorem inner_safe (gap:FaceGap x b l r z) (u:NumSpace p) (e:u∈Icc (-(l z.2)) (l z.2))
    (h:‖z.1-u‖<1/(n:ℝ)^2):z∈movingCube x b:=by
  intro j
  let i:=linearSlot j
  have a: |u i|≤l z.2 i:=abs_le.mpr ⟨e.1 i,e.2 i⟩
  have c:|z.1 i-u i|≤1/(n:ℝ)^2:=(num_close u z.1 h j).le
  exact (abs_le.mpr (by
      constructor <;>linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp c).1,
        (abs_le.mp c).2]) : |z.1 i|≤l z.2 i+1/(n:ℝ)^2).trans (gap j).1

theorem outer_safe (gap:FaceGap x b l r z) (e:z∈movingCube x b) (u:NumSpace p)
    (h:‖z.1-u‖<1/(n:ℝ)^2):u∈Icc (-(r z.2)) (r z.2):=by
  have y(i:degreeSlots p 1):|u i|≤r z.2 i:=by
    obtain ⟨j,rfl⟩:=linearSlot_surj p i
    have a:|z.1 (linearSlot j)|≤movingWidth (planeScatter x z) b j:=e j
    have c:=(num_close u z.1 h j).le
    refine le_trans ?_ (gap j).2
    rw [abs_le]
    constructor <;>linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp c).1,
      (abs_le.mp c).2]
  exact ⟨fun i=>(abs_le.mp (y i)).1,fun i=>(abs_le.mp (y i)).2⟩

theorem box_squeeze (q:KernelLaw n T w K) (tn:0≤T)
    (gap:FaceGap x b l r z) (one:χ z.2=1):
    (bandTrial 4 n (boxProfile w χ l) z).re ≤
      (movingCube x b).indicator (fun _=>(1:ℝ)) z + T/(n:ℝ)^2 ∧
    (movingCube x b).indicator (fun _=>(1:ℝ)) z ≤
      (bandTrial 4 n (boxProfile w χ r) z).re + T/(n:ℝ)^2:=by
  rw [box_identity q,box_identity q,one,one_mul,one_mul]
  by_cases e:z∈movingCube x b
  · rw [indicator_of_mem e]
    exact ⟨(q.box_unit _ _).2.trans (le_add_of_nonneg_right (by positivity)),
      q.box_high _ _ (outer_safe gap e)⟩
  rw [indicator_of_not_mem e,zero_add]
  exact ⟨q.box_low _ _ (fun u hu=>le_of_not_gt fun k=>e (inner_safe gap u hu k)),
    add_nonneg (q.box_unit _ _).1 (by positivity)⟩

#print axioms box_squeeze

end SelfNormalized.TwoRunBounds
end
