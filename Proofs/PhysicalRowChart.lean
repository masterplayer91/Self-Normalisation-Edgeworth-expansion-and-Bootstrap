import ActualRetainedRows
open MeasureTheory Finset Real Set Filter Matrix
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments

def pathScatter {p:ℕ}(R L N:Entries p)(w:Plane):Entries p:=fun i j=>R i j+w.1^2*L i j+w.2^2*N i j
def pathShift {p:ℕ}(R L N:Entries p)(x y:Vec p)(w:Plane):Vec p:=fun i=>(w.1*x i+w.2*y i)/sqrt (pathScatter R L N w i i)
def pathPrecision {p:ℕ}(H R L N:Entries p)(w:Plane):Entries p:=fun i j=>
  sqrt (pathScatter R L N w i i)*H i j*sqrt (pathScatter R L N w j j)

theorem path_zero {p:ℕ}(H R L N:Entries p)(x y:Vec p)(diag:∀i,R i i=1):
    pathScatter R L N 0=R ∧ pathShift R L N x y 0=0 ∧ pathPrecision H R L N 0=H:=by
  refine ⟨?_,?_,?_⟩
  · funext i j;simp [pathScatter]
  · funext i;simp [pathShift]
  · funext i j;simp [pathPrecision,pathScatter,diag]

theorem paths_smooth {p:ℕ}(r:ℕ)(H R L N:Entries p)(x y:Vec p)(diag:∀i,R i i=1):
    ContDiffAt ℝ r (pathPrecision H R L N) 0 ∧ ContDiffAt ℝ r (pathShift R L N x y) 0 ∧ ContDiffAt ℝ r (pathScatter R L N) 0:=by
  have sm(i j:Fin p):ContDiff ℝ r (fun w:Plane=>pathScatter R L N w i j):=
    (contDiff_const.add ((contDiff_fst.pow 2).mul contDiff_const)).add ((contDiff_snd.pow 2).mul contDiff_const)
  have pos(i):0<pathScatter R L N 0 i i:=by simp [pathScatter,diag]
  have sd(i:Fin p):ContDiffAt ℝ r (fun w=>sqrt (pathScatter R L N w i i)) 0:=(sm i i).contDiffAt.sqrt (pos i).ne'
  constructor
  · apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j
    exact ((sd i).mul contDiffAt_const).mul (sd j)
  constructor
  · apply contDiffAt_pi.mpr;intro i
    exact ((contDiffAt_fst.mul contDiffAt_const).add (contDiffAt_snd.mul contDiffAt_const)).div (sd i) (sqrt_pos.mpr (pos i)).ne'
  · apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j;exact (sm i j).contDiffAt

/-- In the actual two row paths, L and N may each be either a row outer
product or the reference scatter.  Their choice drops out of both retained
coefficients, including for a mixed real-row/Gaussian-row path. -/
theorem physical_row_coefficients {p:ℕ}(A H:Mat (p+1))(L N:Entries (p+1))(x y:Vec (p+1))
    (diag:∀i,(A*A.transpose) i i=1)(iv:H*(A*A.transpose)=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(al:η<a)(au:a<1-η)
    (sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (Q₁ Q₂ B₁₁ B₁₂ B₂₂:Plane→ℝ)
    (q₁:ContDiff ℝ 6 Q₁)(q₂:ContDiff ℝ 6 Q₂)(b₁:ContDiff ℝ 6 B₁₁)(b₂:ContDiff ℝ 6 B₁₂)(b₃:ContDiff ℝ 6 B₂₂):
    let R:Entries (p+1):=A*A.transpose
    let F:=fittedReference (p+1) (pathPrecision H R L N) (pathShift R L N x y) (pathScatter R L N) a
    let u:=levelForm Q₁ Q₂ B₁₁ B₁₂ B₂₂
    let D:=fun t:Plane=>F (t,u t)-F (t,0)
    rowCoefficient 4 0 D=Q₁ 0 ∧ rowCoefficient 3 3 D=B₁₂ 0:=by
  intro R F u D
  obtain ⟨ss,vs,hs⟩:=path_zero H R L N x y diag
  obtain ⟨sh,sv,sc⟩:=paths_smooth 7 H R L N x y diag
  have pos(i):0<pathScatter R L N 0 i i:=by rw [ss];change 0<(A*A.transpose) i i;rw [diag];norm_num
  have cov:A*A.transpose=Matrix.of (corrEntries (pathScatter R L N 0)):=by ext i j;rw [ss];simp [corrEntries,standardized,diag,R]
  exact fitted_reference_coefficients p A _ _ _ sh sv sc vs pos cov (by rw [hs];exact iv) kp Kp ep al au sp _ _ _ _ _ q₁ q₂ b₁ b₂ b₃
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.physical_row_coefficients
