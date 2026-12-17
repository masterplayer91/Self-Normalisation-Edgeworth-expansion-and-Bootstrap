import RawTensorCoefficients
open MeasureTheory Finset Real Set Matrix
open scoped BigOperators Matrix ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder RowCoefficient CubeTensorMoments CubeDensityChart GrowingGaussian

abbrev RawCubeShape (p:ℕ):= Entries p × Entries p × ℝ
def cubeRawMark {p}(s:RawCubeShape p)(w:List (Slot p)):=rawGaussianMark w (s.2,0)
def rawBase {p}(s:RawCubeShape p):=boxAction 6 (fun w=>cubeFourthBase s.1 w*cubeRawMark s w)
def rawFourth {p}(s:RawCubeShape p)(i:Slots p 4):=boxAction 6 (fun w=>cubeFourthWeight w i*cubeRawMark s w)
def rawPaired {p}(s:RawCubeShape p)(i j:Slots p 3):=boxAction 6 (fun w=>cubePairWeight w i j*cubeRawMark s w)

private theorem box_right {p}(m:ℕ)(c:ℝ)(f:List (Slot p)→ℝ):
    boxAction m (fun w=>f w*c)=boxAction m f*c:=by simpa only [mul_comm c] using boxActionSmul m c f

private theorem right_lin {p α}[Fintype α](l:List (Slot p)→α→ℝ)(U:α→ℝ)(h:List (Slot p)→ℝ):
    boxAction 6 (fun w=>lin (l w) U*h w)=lin (fun i=>boxAction 6 (fun w=>l w i*h w)) U:=by
  have eq(w:List (Slot p)):lin (l w) U*h w=∑i,(l w i*h w)*U i:=by simp only [lin,Finset.sum_mul];apply sum_congr rfl;intro i _;ring
  simp_rw [eq];rw [boxActionSum];unfold lin;apply sum_congr rfl;intro i _;exact box_right 6 _ _

theorem right_bil {p α}[Fintype α](l:List (Slot p)→α→α→ℝ)(U:α→ℝ)(h:List (Slot p)→ℝ):
    boxAction 6 (fun w=>CubeTensorMoments.bil (l w) U U*h w)=
      CubeTensorMoments.bil (fun i j=>boxAction 6 (fun w=>l w i j*h w)) U U:=by
  have eq(w:List (Slot p)):CubeTensorMoments.bil (l w) U U*h w=∑i,∑j,(l w i j*h w)*(U i*U j):=by
    simp only [CubeTensorMoments.bil,Finset.sum_mul];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  simp_rw [eq];rw [boxActionSum];unfold CubeTensorMoments.bil;apply sum_congr rfl;intro i _
  rw [boxActionSum];apply sum_congr rfl;intro j _;rw [box_right,mul_assoc]

/-- The Section 2 coefficient on centered cubes is exactly a smooth covariance
term plus a contraction with the fourth tensor and a pairing of third tensors.
This is the canonical uncalibrated coefficient for any standardized population,
including every nondegenerate empirical parent. -/
theorem genuine_raw_cube_coefficient {p}[NeZero p](P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 4 M)
    (A H:Mat p)(inv:H*(A*A.transpose)=1)(dh:0<H.det){t:ℝ}(tp:0<t):
    let s:RawCubeShape p:=(correl P,H,t)
    signedCoefficient P A (cube t) 4 2 =
      rawBase s + lin (rawFourth s) (moment P 4) + CubeTensorMoments.bil (rawPaired s) (moment P 3) (moment P 3):=by
  intro s;rw [←actualEdgeAction P A (cube t) 4 2 6 (by decide)]
  have mkw(w:List (Slot p)):evalWord (gaussianBoundary A (cube t)) w 0=cubeRawMark s w:=
    true_raw_mark A H inv dh tp w 0 (by simp)
  simp_rw [second_word_tensors P std m,mkw,add_mul]
  rw [boxActionAdd,boxActionAdd,right_lin,right_bil];rfl

private theorem box_smooth {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{p m r:ℕ}
    (f:E→List (Slot p)→ℝ)(x:E)(s:∀w,ContDiffAt ℝ r (fun y=>f y w) x):
    ContDiffAt ℝ r (fun y=>boxAction m (f y)) x:=by
  unfold boxAction boxAt
  apply ContDiffAt.sum;intro d _;apply ContDiffAt.sum;intro k _;apply ContDiffAt.sum;intro pat _
  split
  · exact ContDiffAt.sum (fun i _=>s _)
  · exact contDiffAt_const

private theorem fourth_base_smooth {p}(r:ℕ)(w:List (Slot p))(s:RawCubeShape p):
    ContDiffAt ℝ r (fun z:RawCubeShape p=>cubeFourthBase z.1 w) s:=by
  have q(i j:Fin p):ContDiffAt ℝ r (fun z:RawCubeShape p=>z.1 i j) s:=
    ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp contDiff_fst)).contDiffAt
  unfold cubeFourthBase;split <;> first | exact contDiffAt_const | exact ((q _ _).div_const _).neg | exact (((q _ _).mul (q _ _)).div_const _).neg

theorem raw_coefficients_smooth {p}(r:ℕ)(s:RawCubeShape p)(det:0<Matrix.det s.2.1):
    ContDiffAt ℝ r rawBase s ∧ (∀i,ContDiffAt ℝ r (fun z=>rawFourth z i) s) ∧
      (∀i j,ContDiffAt ℝ r (fun z=>rawPaired z i j) s):=by
  have mk(w:List (Slot p)):ContDiffAt ℝ r (fun z:RawCubeShape p=>cubeRawMark z w) s:=
    (raw_mark_smooth w r (s.2,0) det (by simp)).comp s (contDiff_snd.prodMk contDiff_const).contDiffAt
  exact ⟨box_smooth _ _ (fun w=>(fourth_base_smooth r w s).mul (mk w)),
    fun i=>box_smooth _ _ (fun w=>contDiffAt_const.mul (mk w)),fun i j=>box_smooth _ _ (fun w=>contDiffAt_const.mul (mk w))⟩
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.genuine_raw_cube_coefficient
#print axioms SelfNormalized.EmpiricalPrepivot.raw_coefficients_smooth
