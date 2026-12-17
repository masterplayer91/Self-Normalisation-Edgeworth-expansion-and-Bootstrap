import PhysicalRowChart
open MeasureTheory Finset Real Set Filter Matrix
open scoped ContDiff BigOperators Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments

abbrev Fourth (p:ℕ):=Entries p→Tensor p 4
abbrev Paired (p:ℕ):=Entries p→Slots p 3→Slots p 3→ℝ

def lowerScatter {p:ℕ}(R:Entries p)(x:Vec p)(b:Bool):Entries p:=if b then fun i j=>x i*x j else R
def upperMark {p:ℕ}(d:ℕ)(x:Vec p)(b:Bool):Tensor p d:=if b then mark d x else 0

/-- One of the four actual real row / Gaussian reference row paths at
z=0. Real rows carry their own second, third and fourth monomials and
reference rows carry their population scatter and zero high marks. -/
def choiceResponse {p:ℕ}(A H:Mat p)(k:Fourth p)(g:Paired p)(a:ℝ)
    (x y z z':Vec p)(i j:Bool)(w:Plane):ℝ:=
  let R:Entries p:=A*A.transpose
  let L:=lowerScatter R x i;let N:=lowerScatter R y j
  let S:=pathScatter R L N
  let U:=upperMark 3 x i;let V:=upperMark 3 y j
  let f:=fittedReference p (pathPrecision H R L N) (pathShift R L N (if i then x else z) (if j then y else z')) S a
  let u:=levelForm (fun v=>lin (k (S v)) (upperMark 4 x i)) (fun v=>lin (k (S v)) (upperMark 4 y j))
    (fun v=>CubeTensorMoments.bil (g (S v)) U U) (fun v=>CubeTensorMoments.bil (g (S v)) U V+CubeTensorMoments.bil (g (S v)) V U)
    (fun v=>CubeTensorMoments.bil (g (S v)) V V)
  f (w,u w)-f (w,0)

theorem choice_coeff {p:ℕ}(A H:Mat (p+1))(k:Fourth (p+1))(g:Paired (p+1))(a:ℝ)
    (diag:∀i,(A*A.transpose) i i=1)(iv:H*(A*A.transpose)=1)
    {κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(al:η<a)(au:a<1-η)(sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (sk:∀c,ContDiff ℝ 6 (fun S=>k S c))(sg:∀c d,ContDiff ℝ 6 (fun S=>g S c d))
    (x y z z':Vec (p+1))(i j:Bool):
    let R:Entries (p+1):=A*A.transpose
    rowCoefficient 4 0 (choiceResponse A H k g a x y z z' i j)=lin (k R) (upperMark 4 x i) ∧
    rowCoefficient 3 3 (choiceResponse A H k g a x y z z' i j)=
      CubeTensorMoments.bil (g R) (upperMark 3 x i) (upperMark 3 y j)+CubeTensorMoments.bil (g R) (upperMark 3 y j) (upperMark 3 x i):=by
  intro R
  let L:=lowerScatter R x i;let N:=lowerScatter R y j
  let S:=pathScatter R L N
  have ss:ContDiff ℝ 6 S:=by
    apply contDiff_pi.mpr;intro u;apply contDiff_pi.mpr;intro b
    exact (contDiff_const.add ((contDiff_fst.pow 2).mul contDiff_const)).add ((contDiff_snd.pow 2).mul contDiff_const)
  have s₁(T:Tensor (p+1) 4):ContDiff ℝ 6 (fun w=>lin (k (S w)) T):=
    ContDiff.sum (fun c _=>((sk c).comp ss).mul contDiff_const)
  have s₂(T V:Tensor (p+1) 3):ContDiff ℝ 6 (fun w=>CubeTensorMoments.bil (g (S w)) T V):=
    ContDiff.sum (fun c _=>ContDiff.sum (fun d _=>(((sg c d).comp ss).mul contDiff_const).mul contDiff_const))
  have u:=physical_row_coefficients A H L N (if i then x else z) (if j then y else z') diag iv kp Kp ep al au sp
    _ _ _ _ _ (s₁ (upperMark 4 x i)) (s₁ (upperMark 4 y j)) (s₂ (upperMark 3 x i) (upperMark 3 x i))
    ((s₂ (upperMark 3 x i) (upperMark 3 y j)).add (s₂ (upperMark 3 y j) (upperMark 3 x i))) (s₂ (upperMark 3 y j) (upperMark 3 y j))
  have sz:S 0=R:=(path_zero H R L N x y diag).1
  change rowCoefficient 4 0 (choiceResponse A H k g a x y z z' i j)=lin (k (S 0)) (upperMark 4 x i) ∧
    rowCoefficient 3 3 (choiceResponse A H k g a x y z z' i j)=
      CubeTensorMoments.bil (g (S 0)) (upperMark 3 x i) (upperMark 3 y j)+CubeTensorMoments.bil (g (S 0)) (upperMark 3 y j) (upperMark 3 x i) at u
  simpa only [sz] using u

def signed4 {p:ℕ}(A H:Mat p)(k:Fourth p)(g:Paired p)(a:ℝ)(x z:Vec p):ℝ:=
  rowCoefficient 4 0 (choiceResponse A H k g a x 0 z 0 true false)-
  rowCoefficient 4 0 (choiceResponse A H k g a x 0 z 0 false false)

def signed33 {p:ℕ}(A H:Mat p)(k:Fourth p)(g:Paired p)(a:ℝ)(x y z z':Vec p):ℝ:=
  let c:=fun i j=>rowCoefficient 3 3 (choiceResponse A H k g a x y z z' i j)
  c true true-c false true-c true false+c false false

theorem signed_coefficients {p:ℕ}(A H:Mat (p+1))(k:Fourth (p+1))(g:Paired (p+1))(a:ℝ)
    (diag:∀i,(A*A.transpose) i i=1)(iv:H*(A*A.transpose)=1)
    {κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(al:η<a)(au:a<1-η)(sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (sk:∀c,ContDiff ℝ 6 (fun S=>k S c))(sg:∀c d,ContDiff ℝ 6 (fun S=>g S c d))
    (x y z z':Vec (p+1)):
    let R:Entries (p+1):=A*A.transpose
    signed4 A H k g a x z=lin (k R) (mark 4 x) ∧
    signed33 A H k g a x y z z'=CubeTensorMoments.bil (g R) (mark 3 x) (mark 3 y)+CubeTensorMoments.bil (g R) (mark 3 y) (mark 3 x):=by
  intro R
  have c:=choice_coeff A H k g a diag iv kp Kp ep al au sp sk sg
  constructor
  · unfold signed4;rw [(c x 0 z 0 true false).1,(c x 0 z 0 false false).1];simp [upperMark,lin,R]
  · unfold signed33;dsimp only
    rw [(c x y z z' true true).2,(c x y z z' false true).2,(c x y z z' true false).2,(c x y z z' false false).2];simp [upperMark,CubeTensorMoments.bil,R]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.signed_coefficients
