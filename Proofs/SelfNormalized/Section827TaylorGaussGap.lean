import SelfNormalized.Section827TaylorGaussFace
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
variable {n p m k:ℕ} {a b H T:ℝ}
    {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {x:Rows n p}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}


variable [NeZero p]

theorem gauss_width_gap (ap:0<a) (bu:b<1)
    (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j)
    (diff:16*p*(1/(n:ℝ)^2)≤b-a) (g:Fin n→ℝ) (j:Fin p):
    movingWidth (planeScatter x (gaussPlane x g)) a j + 2*(1/(n:ℝ)^2) ≤
      movingWidth (planeScatter x (gaussPlane x g)) b j:=by
  rw [gauss_scatter]
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have ab:a≤b:=sub_nonneg.mp (le_trans (by positivity) diff)
  have z:=movingWidth_growth (normalizedRows x) j ap ab bu
  have d:=mul_le_mul diff (gauss_col diag j) (by norm_num) (sub_nonneg.mpr ab)
  apply (mul_le_mul_iff_of_pos_left (by positivity:0<4*(p:ℝ))).mp
  linarith only [d,z]

theorem gauss_inner (ap:0<a) (bu:b<1)
    (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j)
    (diff:16*p*(1/(n:ℝ)^2)≤b-a)
    (close:∀i,|ψ 0 i-exactWidth x a 0 i|≤1/(n:ℝ)^2)
    (g:Fin n→ℝ):
    FaceGap x b ψ (outset n (exactWidth x b)) (gaussPlane x g):=by
  intro j
  have h:=abs_le.mp (close (linearSlot j))
  have e:exactWidth x a 0 (linearSlot j)=movingWidth (planeScatter x (gaussPlane x g)) a j:=
    exact_at x a (gaussPlane x g) j
  rw [e] at h
  constructor
  · change ψ 0 (linearSlot j) + _≤_
    linarith only [h.2,gauss_width_gap ap bu diag diff g j]
  exact (exact_gap x b (gaussPlane x g) _ rfl j).2

theorem gauss_outer (ap:0<a) (bu:b<1)
    (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j)
    (diff:16*p*(1/(n:ℝ)^2)≤b-a)
    (close:∀i,|ψ 0 i-exactWidth x b 0 i|≤1/(n:ℝ)^2)
    (g:Fin n→ℝ):
    FaceGap x a (inset n (exactWidth x a)) ψ (gaussPlane x g):=by
  intro j
  have h:=abs_le.mp (close (linearSlot j))
  have e:exactWidth x b 0 (linearSlot j)=movingWidth (planeScatter x (gaussPlane x g)) b j:=
    exact_at x b (gaussPlane x g) j
  rw [e] at h
  constructor
  · exact (exact_gap x a (gaussPlane x g) _ rfl j).1
  change _≤ψ 0 (linearSlot j)
  linarith only [h.1,gauss_width_gap ap bu diag diff g j]

theorem gauss_trial_unit (q:KernelLaw n T w K) (one:χ 0=1) (g:Fin n→ℝ):
    (bandTrial 4 n (boxProfile w χ ψ) (gaussPlane x g)).re∈Icc (0:ℝ) 1:=by
  rw [box_identity q,show χ (gaussPlane x g).2=1 from one,one_mul]
  exact q.box_unit ..

#print axioms gauss_inner
#print axioms gauss_outer

end SelfNormalized.TwoRunBounds
end
