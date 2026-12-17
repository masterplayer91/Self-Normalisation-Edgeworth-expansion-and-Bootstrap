import CriticalMarks
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder EmpiricalCalibration
abbrev Tensor3 (p:ℕ):=Fin p→Fin p→Fin p→ℝ
abbrev FitState (p:ℕ):=(Entries p×ℝ)×Tensor3 p

def fittedThird {p:ℕ}(q:FitState p)(i j k:Fin p):ℝ:=
 q.2 i j k/(sqrt (q.1.1 i i)*sqrt (q.1.1 j j)*sqrt (q.1.1 k k))
def rawCubic {p:ℕ}(q:FitState p):ℝ:=
 (∑i,∑j,∑k,fittedThird q i j k*criticalMark [i,j,k] q.1)/6-
   upperScatterRadius q.1*(∑i,∑j,criticalMark [i,j] q.1*(fittedThird q i j j+fittedThird q i i j))/4
def biasCubic {p:ℕ}(q:FitState p):ℝ:=
 (∑k,(∑l,criticalMark [k,l] q.1)*(∑i,∑j,criticalMark [i,j] q.1*
   (fittedThird q k i j-CubeDensityChart.corrEntries q.1.1 i j*(fittedThird q k i i+fittedThird q k j j)/2)))/(2*fittedDensity q.1)
def quantCubic {p:ℕ}(q:FitState p):ℝ:= -(rawCubic q)/fittedDensity q.1
def doubleCubic {p:ℕ}(q:FitState p):ℝ:=quantCubic q-biasCubic q/fittedDensity q.1

/-- Joint regularity of the actual two Gaussian Edgeworth corrections as
functions of raw scatter, rank and the third-moment tensor. Sign convention:
a three-letter mark differentiates the law in its mean direction. -/
theorem cubic_coefficients_smooth {p:ℕ}(r:ℕ)(A:M (p+1))(S:Entries (p+1))(d:∀i,0<S i i)
    (g:gram A=Matrix.of (CubeDensityChart.corrEntries S)){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)
    (ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))(m:Tensor3 (p+1)):
    let q:FitState (p+1):=((S,a),m)
    ContDiffAt ℝ r rawCubic q ∧ ContDiffAt ℝ r quantCubic q ∧ ContDiffAt ℝ r biasCubic q ∧ ContDiffAt ℝ r doubleCubic q:=by
  intro q
  have e(i j:Fin (p+1)):ContDiffAt ℝ r (fun z:FitState (p+1)=>z.1.1 i j) q:=
    (((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec (p+1)) i)).comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have ev(i j k:Fin (p+1)):ContDiffAt ℝ r (fun z:FitState (p+1)=>z.2 i j k) q:=
    (((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Vec (p+1)) j).comp (contDiff_apply ℝ (Entries (p+1)) i))).comp contDiff_snd).contDiffAt
  have v(i j k:Fin (p+1)):ContDiffAt ℝ r (fun z=>fittedThird z i j k) q:=
    (ev i j k).div ((((e i i).sqrt (d i).ne').mul ((e j j).sqrt (d j).ne')).mul ((e k k).sqrt (d k).ne'))
      (mul_ne_zero (mul_ne_zero (sqrt_pos.mpr (d i)).ne' (sqrt_pos.mpr (d j)).ne') (sqrt_pos.mpr (d k)).ne')
  have mks(w:List (Fin (p+1))):ContDiffAt ℝ r (fun z:FitState (p+1)=>criticalMark w z.1) q:=
    ContDiffAt.comp (g:=criticalMark w) (f:=Prod.fst) q (mark_smooth_law r A S d g kp Kp sp ep eu ha w).1 contDiffAt_fst
  have zc:ContDiffAt ℝ r (fun w:FitState (p+1)=>upperScatterRadius w.1) q:=
    ContDiffAt.comp (g:=upperScatterRadius) (f:=Prod.fst) q ((scatterRadius_smooth (r+1) (by omega) A S d g kp Kp sp ep eu ha).1.of_le (by simp)) contDiffAt_fst
  obtain ⟨fd,fp⟩:=density_smooth_law r A S d g kp Kp sp ep eu ha
  have fc:ContDiffAt ℝ r (fun z:FitState (p+1)=>fittedDensity z.1) q:=ContDiffAt.comp (g:=fittedDensity) (f:=Prod.fst) q fd contDiffAt_fst
  have cor(i j:Fin (p+1)):ContDiffAt ℝ r (fun z:FitState (p+1)=>CubeDensityChart.corrEntries z.1.1 i j) q:=
    (e i j).div (((e i i).sqrt (d i).ne').mul ((e j j).sqrt (d j).ne')) (mul_ne_zero (sqrt_pos.mpr (d i)).ne' (sqrt_pos.mpr (d j)).ne')
  have f1:ContDiffAt ℝ r rawCubic q:=
    ((ContDiffAt.sum fun i _=>ContDiffAt.sum fun j _=>ContDiffAt.sum fun k _=>(v i j k).mul (mks [i,j,k])).div_const 6).sub
      ((zc.mul (ContDiffAt.sum fun i _=>ContDiffAt.sum fun j _=>(mks [i,j]).mul ((v i j j).add (v i i j)))).div_const 4)
  have qa:ContDiffAt ℝ r quantCubic q:=f1.neg.div fc fp.ne'
  have b:ContDiffAt ℝ r biasCubic q:=
    (ContDiffAt.sum fun k _=>(ContDiffAt.sum fun l _=>mks [k,l]).mul
      (ContDiffAt.sum fun i _=>ContDiffAt.sum fun j _=>(mks [i,j]).mul
        ((v k i j).sub (((cor i j).mul ((v k i i).add (v k j j))).div_const 2)))).div
      (contDiffAt_const.mul fc) (mul_ne_zero (by norm_num) fp.ne')
  exact ⟨f1,qa,b,qa.sub (b.div fc fp.ne')⟩

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.cubic_coefficients_smooth
