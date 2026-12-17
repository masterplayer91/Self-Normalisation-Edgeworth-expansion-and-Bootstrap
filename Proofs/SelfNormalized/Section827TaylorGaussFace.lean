import SelfNormalized.Section827TaylorGaussCF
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

theorem gauss_scatter (x:Rows n p) (g:Fin n→ℝ):
    planeScatter x (gaussPlane x g)=sampleScatter (normalizedRows x):=by
  ext i j
  simp only [planeScatter,sampleScatter,gaussPlane,Matrix.of_apply,Pi.zero_apply,add_zero]

theorem gauss_col (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j) (j:Fin p):
    1/2≤columnNorm (normalizedRows x) j:=by
  rw [←sampleScatter_diag]
  have h:=diag j
  have g:=Real.sqrt_nonneg (sampleScatter (normalizedRows x) j j)
  nlinarith only [h,g,Real.sq_sqrt (show 0≤sampleScatter (normalizedRows x) j j by linarith)]

theorem gauss_mem (g:Fin n→ℝ) (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j):
    gaussPlane x g ∈ movingCube x b ↔
      ∀j,|(∑i,g i*normalizedRows x i j)/columnNorm (normalizedRows x) j| ≤
        factorRadius (rankFactor (sampleScatter (normalizedRows x))) b:=by
  unfold movingCube
  apply forall_congr'
  intro j
  have pos:0<columnNorm (normalizedRows x) j:=lt_of_lt_of_le (by norm_num) (gauss_col diag j)
  have eq:planeNumerator (gaussPlane x g) j=∑i,g i*normalizedRows x i j:=
    observed_numerator x g j
  rw [eq,movingWidth,gauss_scatter,sampleScatter_diag,abs_div,abs_of_pos pos,div_le_iff₀ pos]

def gaussCube (x:Rows n p) (b:ℝ):Set (Fin n→ℝ):=(gaussPlane x) ⁻¹' movingCube x b

theorem gaussian_exact (bp:0<b) (bu:b<1) (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j):
    MeasurableSet (gaussCube x b) ∧ (gaussRows n).real (gaussCube x b)=b:=by
  let y:=normalizedRows x
  let A:=rankFactor (sampleScatter y)
  let q:=factorRadius A b
  have e:gaussCube x b={g:Fin n→ℝ|∀j,|(∑i,g i*y i j)/columnNorm y j|≤q}:=
    Set.ext fun g=>gauss_mem g diag
  rw [e]
  constructor
  · rw [setOf_forall]
    exact MeasurableSet.iInter fun j=>measurableSet_le (by fun_prop) measurable_const
  have z:¬∃j,columnNorm y j=0:=by
    rintro ⟨j,hj⟩
    exact (lt_of_lt_of_le (by norm_num:0<(1/2:ℝ)) (gauss_col diag j)).ne' hj
  have h:cubeRank y q=b:=(cubeRank_factor y q).trans
    (gaussian_cube_level A (rankFactor_diag y) (sub_pos.mpr bu) bp (by linarith)).2.2.2
  rw [cubeRank,if_neg z] at h
  exact h

def faceTest (x:Rows n p) (b:ℝ) (g:Fin n→ℝ):ℝ :=
  (movingCube x b).indicator (fun _=>(1:ℝ)) (gaussPlane x g)

theorem gaussian_face (bp:0<b) (bu:b<1) (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j):
    Integrable (faceTest x b) (gaussRows n) ∧ (∫g,faceTest x b g ∂gaussRows n)=b:=by
  obtain ⟨m,e⟩:=gaussian_exact bp bu diag
  have f:faceTest x b=(gaussCube x b).indicator (fun _=>(1:ℝ)):=by
    funext g
    by_cases h:g∈gaussCube x b
    · rw [indicator_of_mem h]
      exact indicator_of_mem (show gaussPlane x g ∈ movingCube x b from h) _
    rw [indicator_of_not_mem h]
    exact indicator_of_not_mem (show gaussPlane x g ∉ movingCube x b from h) _
  rw [f]
  refine ⟨(integrable_const _).indicator m,?_⟩
  rw [integral_indicator m,setIntegral_const,e,smul_eq_mul,mul_one]

#print axioms gaussian_exact
#print axioms gaussian_face

end SelfNormalized.TwoRunBounds
end
