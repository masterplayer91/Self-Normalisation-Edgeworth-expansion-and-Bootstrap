import CorrectedFace
import CriticalCurve
open MeasureTheory Real Set Finset Filter
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder EmpiricalCalibration

/-- True directional derivative of the one-sided Gaussian radius with respect
to its level; the input scatter may be any nonsingular correlation matrix. -/
theorem level_tangent {p:ℕ}(j:Fin (p+1)){κ K η a B:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)
    (S:Entries (p+1))(s:(S,a)∈spectralClass (p+1) κ K η B):
    (fderiv ℝ (fittedThreshold j) (S,a)) (0,1)=(fittedDensity (S,a))⁻¹:=by
  rcases s with ⟨_,ha,sy,dg,sp⟩
  change ∀i,S i i=1 at dg
  let R:=Matrix.of S;let A:=factorOf R
  have gs:gram A=R:=gram_factorOf R (ps_of_spectrum R (Matrix.ext (fun i j=>sy j i)) kp.le sp)
  have d(i):0<S i i:=by rw [dg];norm_num
  have corr:gram A=Matrix.of (CubeDensityChart.corrEntries S):=by rw [gs];ext i j;change S i j=S i j/(sqrt (S i i)*sqrt (S j j));simp [dg]
  have sp':spectrum (gram A) κ K:=gs ▸ sp
  have eqr(t:ℝ):upperScatterRadius (S,t)=critical A false t:=by
    obtain ⟨iv,_,_,_⟩:=GaussianOrthant.covariance_precision_bounds (gram A) (sym_gram A) kp Kp
      (fun x=>(sp' x).1) (fun x=>(sp' x).2)
    have e:=radius_at_law A (gram A)⁻¹ iv t;rw [corr] at e;exact e
  have sd:ContDiffAt ℝ 2 (fittedThreshold j) (S,a):=by
    have dc:ContDiffAt ℝ 2 (fun s:Entries (p+1)×ℝ=>s.1 j j) (S,a):=(((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec (p+1)) j)).comp contDiff_fst).contDiffAt
    exact (dc.sqrt (d j).ne').mul (scatterRadius_smooth 2 (by decide) A S d corr kp Kp sp' ep eu ha).1
  have tt:HasDerivAt (fun t:ℝ=>a+t) 1 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_add a
  have use:=critical_curve (fun _=>A) 0 (by simp) kp Kp sp' (by filter_upwards with t i;rw [gs];exact dg i)
      (fun i j=>by simpa using hasDerivAt_const (0:ℝ) (gram A i j)) (fun t=>a+t) tt ep eu (by simpa using ha)
  have den:fittedDensity (S,a)=thresholdDensity A (critical A false a):=by
    simp only [fittedDensity,thresholdDensity,fun i=>(mark_smooth_law 2 A S d corr kp Kp sp' ep eu ha [i]).2]
  have tr:HasDerivAt (fun t:ℝ=>fittedThreshold j (S,a+t)) ((fderiv ℝ (fittedThreshold j) (S,a)) (0,1)) 0:=by
    have R:HasDerivAt (fun t:ℝ=>(S,a+t)) (0,1) 0:=(hasDerivAt_const _ _).prodMk tt
    have dp:=sd.differentiableAt (by norm_num)
    have base:DifferentiableAt ℝ (fittedThreshold j) (S,a+(0:ℝ)):=by simpa using dp
    simpa using base.hasFDerivAt.comp_hasDerivAt 0 R
  have eqn:(fun t:ℝ=>fittedThreshold j (S,a+t))=fun t=>critical A false (a+t):=by funext t;simp [fittedThreshold,dg,eqr]
  rw [eqn] at tr
  have dr:HasDerivAt (fun t:ℝ=>critical A false (a+t)) ((fittedDensity (S,a))⁻¹) 0:=by
    simpa [covBoundary,den,one_div] using use
  exact tr.unique dr

/-- Uniform local Taylor formula and bound on the reciprocal density; usable
at empirical as well as population correlation matrices. -/
theorem uniform_level_tangent (p:ℕ){κ K η B:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2):
    ∃d C:ℝ,0<d ∧ 0≤C ∧ ∀(S:Entries (p+1))(a:ℝ),(S,a)∈spectralClass (p+1) κ K η B →
      |(fittedDensity (S,a))⁻¹|≤C ∧ ∀w:ℝ, |w|≤d →
      |upperScatterRadius (S,a+w)-upperScatterRadius (S,a)-w/fittedDensity (S,a)|≤C*w^2:=by
  obtain ⟨d,C,dp,c0,est⟩:=fitted_uniform_taylor p (B:=B) kp Kp ep eu
  refine ⟨d,C,dp,c0,?_⟩;intro S a mem
  let L:=fderiv ℝ (fittedThreshold (0:Fin (p+1))) (S,a)
  have le:L (0,1)=(fittedDensity (S,a))⁻¹:=level_tangent 0 kp Kp ep eu S mem
  have bd:=est 0 (S,a) mem
  have bb:‖L (0,1)‖≤C:=(L.le_opNorm _).trans (by simpa [Prod.norm_def] using bd.1)
  refine ⟨by simpa only [Real.norm_eq_abs,le] using bb,?_⟩
  intro w limits
  have wz:‖((0,w):Entries (p+1)×ℝ)‖=|w|:=by simp [Prod.norm_def,Real.norm_eq_abs]
  have Lw:L (0,w)=w/fittedDensity (S,a):=by
    rw [show ((0,w):Entries (p+1)×ℝ)=w • (0,1) by ext <;>simp,map_smul,le,smul_eq_mul,div_eq_mul_inv]
  have out:=bd.2 (0,w) (wz ▸ limits)
  change |fittedThreshold 0 ((S,a)+(0,w))-fittedThreshold 0 (S,a)-L (0,w)|≤_ at out
  rw [Lw,wz,sq_abs] at out
  have sg:S 0 0=1:=mem.2.2.2.1 0
  simpa [fittedThreshold,sg] using out
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.uniform_level_tangent
