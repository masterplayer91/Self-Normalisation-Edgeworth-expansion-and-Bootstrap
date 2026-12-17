import SpectralTaylor
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder EmpiricalCalibration

def rowScatter {p:ℕ}(R:Entries p)(y:Vec p):Entries p:=fun i j=>y i*y j-R i j

/-- Action of the actual plug-in critical-face derivative on one empirical
scatter increment. This identity displays the diagonal studentization
contribution separately from the estimated-correlation contribution. -/
theorem row_jacobian {p:ℕ}(R:Entries (p+1))(sy:∀i j,R i j=R j i)(unit:∀i,R i i=1)
  {κ K a η:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (Matrix.of R) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))
  (y:Vec (p+1))(j:Fin (p+1)):
    let A:=factorOf (Matrix.of R);let z:=critical A false a
    (fderiv ℝ (fittedThreshold j) (R,a)) (rowScatter R y,0)=
      ((y j)^2-1)*z/2+quantileInfluence (fun i k=>ddWord (factorBox A (fun _=>Iic z)) [i,k] 0) R (thresholdDensity A z) y:=by
  intro A z
  let S:=fun t:ℝ=>R+t • rowScatter R y
  let T:=fun t=>contamCorr (Matrix.of R) y t
  let D:=fun t=>factorOf (T t)
  have sc(t): (T t).transpose=T t:=by
    ext i k;simp [T,contamCorr,Matrix.transpose_apply,sy k i,mul_comm,Matrix.of_apply]
  have t0:T 0=Matrix.of R:=by ext i k;simp [T,contamCorr]
  have s0:S 0=R:=by simp [S]
  have dd:∀ᶠt in 𝓝 (0:ℝ),∀i,0<S t i i:=by
    apply eventually_all.mpr;intro i
    have c:ContinuousAt (fun t=>S t i i) (0:ℝ):=by dsimp [S,rowScatter];fun_prop
    exact c (isOpen_Ioi.mem_nhds (show 0<S 0 i i by rw [s0,unit];norm_num))
  have cov(t:ℝ):Matrix.of (CubeDensityChart.corrEntries (S t))=T t:=by
    ext i k;simp [CubeDensityChart.corrEntries,standardized,S,T,contamCorr,rowScatter,unit,pow_two]
  have reg:=local_spectrum T kp (t0 ▸ sp) (fun i k=>(corr_direction ((Matrix.of R) i k) (y i) (y k)).continuousAt)
  have law:∀ᶠt in 𝓝 (0:ℝ),upperScatterRadius (S t,a)=critical (D t) false a:=by
    filter_upwards [reg,dd] with t st d
    have g:=gram_factorOf (T t) (ps_of_spectrum _ (sc t) (half_pos kp).le st)
    exact (scatterRadius_smooth 2 (by decide) (D t) (S t) d (g.trans (cov t).symm)
      (half_pos kp) (add_pos Kp (half_pos kp)) (g ▸ st) ep eu ha).2
  have at0:=mem_of_mem_nhds law
  change upperScatterRadius (S 0,a)=critical (D 0) false a at at0
  have d0:D 0=A:=congrArg factorOf t0
  have q0:upperScatterRadius (S 0,a)=z:=by simpa only [d0] using at0
  have Dq:HasDerivAt (fun t=>upperScatterRadius (S t,a))
     (quantileInfluence (fun i k=>ddWord (factorBox A (fun _=>Iic z)) [i,k] 0) R (thresholdDensity A z) y) 0:=
    (fitted_critical_influence (Matrix.of R) (Matrix.ext (fun i k=>sy k i)) unit kp Kp sp y ep eu ha).congr_of_eventuallyEq law
  have Sjj:HasDerivAt (fun t=>S t j j) ((y j)^2-1) 0:=by
    change HasDerivAt (fun t:ℝ=>R j j+t*(y j*y j-R j j)) _ 0
    rw [unit,←pow_two];simpa using ((hasDerivAt_id (0:ℝ)).mul_const ((y j)^2-1)).const_add 1
  have H:= (Sjj.sqrt (show S 0 j j≠0 by rw [s0,unit];norm_num)).mul Dq
  have g0:=gram_factorOf (Matrix.of R) (ps_of_spectrum _ (Matrix.ext (fun i k=>sy k i)) kp.le sp)
  have cov0:gram A=Matrix.of (CubeDensityChart.corrEntries R):=by exact g0.trans ((cov 0).trans t0 |>.symm.trans (congrArg (fun W=>Matrix.of (CubeDensityChart.corrEntries W)) s0))
  have sm:= (scatterRadius_smooth 2 (by decide) A R (fun i=>by rw [unit];norm_num) cov0 kp Kp (g0 ▸ sp) ep eu ha).1
  have dc:ContDiffAt ℝ 2 (fun w:Entries (p+1)×ℝ=>w.1 j j) (R,a):=(((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec (p+1)) j)).comp contDiff_fst).contDiffAt
  have df:ContDiffAt ℝ 2 (fittedThreshold j) (R,a):=(dc.sqrt (show R j j≠0 by rw [unit];norm_num)).mul sm
  have line:HasDerivAt (fun t:ℝ=>(S t,a)) (rowScatter R y,0) 0:= by
    exact (((hasDerivAt_id (0:ℝ)).smul_const (rowScatter R y)).const_add R |>.congr_deriv (by simp)).prodMk (hasDerivAt_const _ _)
  have di:HasFDerivAt (fittedThreshold j) (fderiv ℝ (fittedThreshold j) (R,a)) (S 0,a):=by rw [s0];exact (df.differentiableAt (by norm_num)).hasFDerivAt
  have de:HasDerivAt (fun t:ℝ=>fittedThreshold j (S t,a)) ((fderiv ℝ (fittedThreshold j) (R,a)) (rowScatter R y,0)) 0:=HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>(S t,a)) 0 di line
  have rhs:=de.unique H
  rw [q0,s0,unit] at rhs
  simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using rhs

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.row_jacobian
