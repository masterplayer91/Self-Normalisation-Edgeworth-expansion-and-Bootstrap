import PhysicalRowChart
open MeasureTheory ProbabilityTheory Real Matrix Set Metric Finset
open scoped Matrix BigOperators ContDiff Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments
/-- Diagonal rescaling in the genuine reference normal integral; this
identifies the moving-precision formula with the same physical Gaussian
draw throughout a two-row Taylor path. -/
theorem physical_gaussian_probability {p:ℕ}(A H:Mat p)(iv:H*(A*A.transpose)=1)
    (R L N:Entries p)(x y:Vec p)(w:Plane)(pos:∀i,0<pathScatter R L N w i i)
    {t:ℝ}(tp:0<t):
    let D:=fun i=>sqrt (pathScatter R L N w i i)
    ((Measure.pi (fun _:Fin p=>gaussianReal 0 1)) {v:Vec p|
      ‖fun i=>(A.mulVec v i+w.1*x i+w.2*y i)/D i‖≤t}).toReal=
    normalized p ((pathPrecision H R L N w,pathShift R L N x y w),t):=by
  intro D
  let Q:Mat p:=Matrix.diagonal D
  let I:Mat p:=Matrix.diagonal (fun i=>(D i)⁻¹)
  let B:=I*A
  have dp(i):0<D i:=sqrt_pos.mpr (pos i)
  have qi:Q*I=1:=by ext i j;by_cases h:i=j
                    · subst j;simp [Q,I,(dp i).ne',Matrix.one_apply]
                    · simp [Q,I,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply,h]
  have iq:I*Q=1:=Matrix.mul_eq_one_comm.mp qi
  have miv:(Q*H*Q)*(B*B.transpose)=1:=by
    dsimp only [B];rw [Matrix.transpose_mul,show I.transpose=I from Matrix.diagonal_transpose _]
    calc _= Q*H*(Q*I)*(A*A.transpose)*I:=by simp only [Matrix.mul_assoc]
         _=Q*(H*(A*A.transpose))*I:=by rw [qi,Matrix.mul_one,Matrix.mul_assoc Q H]
         _=1:=by rw [iv,Matrix.mul_one,qi]
  have scale:Q*H*Q=Matrix.of (pathPrecision H R L N w):=by
    ext i j;simp [Q,D,pathPrecision,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_assoc]
  rw [scale] at miv
  let z:=pathShift R L N x y w
  have cv:=shifted_gaussian_cube p B _ miv z tp
  apply Eq.trans _ cv
  clear cv
  unfold gaussianBoundary
  congr 1;congr 1;ext v
  change (‖fun i=>(A.mulVec v i+w.1*x i+w.2*y i)/D i‖≤t) ↔
    (fun j=>((∑l,B j l*v l)+(0:Params p) (.inl j))/sqrt (1+(0:Params p) (.inr j)))+z ∈ closedBall 0 t
  simp only [Pi.zero_apply,add_zero,Real.sqrt_one,div_one,mem_closedBall_zero_iff]
  have bv: (fun j=>∑l,B j l*v l)+z=fun i=>(A.mulVec v i+w.1*x i+w.2*y i)/D i:=by
    funext i;change (B.mulVec v) i+z i=_
    simp only [B,←Matrix.mulVec_mulVec,I,Matrix.mulVec_diagonal,z,pathShift]
    change (D i)⁻¹ * (A.mulVec v i)+(w.1*x i+w.2*y i)/(D i)=_
    ring
  rw [bv]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.physical_gaussian_probability
