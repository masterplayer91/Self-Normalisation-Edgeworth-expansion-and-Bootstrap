import RawCubeCoefficient
import FittedSymbolNormalization
import PhysicalChartDomain
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification EmpiricalGaussian CubeDensityChart EmpiricalCube CubeTensorMoments

open EmpiricalPrice (spectralClass gram_factorOf factorOf ps_of_spectrum)

def rawRankInput {p:ℕ}(s:Entries p×ℝ):RawCubeShape p:=(s.1,invEntries s.1,scatterRadius p s)
def rawFamily0 (p:ℕ):Family0 p:=fun s=>rawBase (rawRankInput s)
def rawFamily4 (p:ℕ):Family4 p:=fun s=>rawFourth (rawRankInput s)
def rawFamily33 (p:ℕ):Family33 p:=fun s=>rawPaired (rawRankInput s)

theorem gram_correlation_chart {p:ℕ}[NeZero p]{κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(ac:a∈Icc η (1-η))
    (A:Mat p)(unit:∀i,(A*A.transpose) i i=1)(sp:spectrum (A*A.transpose) κ K):
    let R:=A*A.transpose
    R⁻¹*R=1 ∧ 0<R.det ∧ 0<(R⁻¹).det ∧ 0<factorRadius A a ∧
    scatterRadius p (R,a)=factorRadius A a ∧ ∀r:ℕ,ContDiffAt ℝ r (scatterRadius p) ((R:Entries p),a):=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    intro R
    have sy(i j):R i j=R j i:=by dsimp [R,Matrix.mul_apply];simp [mul_comm]
    obtain ⟨iv,_,_,_⟩:=GaussianOrthant.covariance_precision_bounds R sy kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
    have di:=congrArg Matrix.det iv;simp only [Matrix.det_mul,Matrix.det_one] at di
    have rp:0<R.det:=by
      have nonneg:0≤R.det:=by dsimp [R];rw [Matrix.det_mul,Matrix.det_transpose];exact mul_self_nonneg _
      exact lt_of_le_of_ne nonneg (by intro hz;rw [←hz,mul_zero] at di;norm_num at di)
    have ih:0<(R⁻¹).det:=by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv];exact inv_pos.mpr rp
    have dg(i):R i i=1:=unit i
    have eq:R=Matrix.of (corrEntries (R:Entries (p+1))):=by
      ext i j;change R i j=R i j/(sqrt (R i i)*sqrt (R j j));rw [dg,dg];simp
    have da:0<a:=ep.trans_le ac.1
    have rad(r:ℕ):=scatter_smooth_gaussian p (r+1) (by omega) A (R:Entries (p+1)) (fun i=>by rw [dg];norm_num) eq kp Kp ep da ac.2 sp
    exact ⟨iv,rp,ih,positive_factor_radius p A unit ep da ac.2,(rad 1).2,fun r=>(rad r).1.of_le (by exact_mod_cast Nat.le_succ r)⟩

theorem spectral_raw_symbol {p:ℕ}[NeZero p]{κ K η B:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η){s:Entries p×ℝ}
    (hs:s∈spectralClass p κ K η B)(r:ℕ):
    ContDiffAt ℝ r (rawFamily0 p) s ∧
    (∀i,ContDiffAt ℝ r (fun z=>rawFamily4 p z i) s) ∧
    (∀i j,ContDiffAt ℝ r (fun z=>rawFamily33 p z i j) s):=by
  let R:=Matrix.of s.1
  have sy:R.transpose=R:=by ext i j;exact hs.2.2.1 j i
  let A:=factorOf R
  have fac:A*A.transpose=R:=gram_factorOf R (ps_of_spectrum R sy kp.le hs.2.2.2.2)
  have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact hs.2.2.2.1 i
  have sp:spectrum (A*A.transpose) κ K:=fac ▸ hs.2.2.2.2
  have z:=gram_correlation_chart kp Kp ep hs.2.1 A dg sp
  rw [fac] at z
  have is:ContDiffAt ℝ r (@invEntries p) s.1:=inv_smooth r z.2.1.ne'
  have input:ContDiffAt ℝ r (@rawRankInput p) s:=contDiffAt_fst.prodMk ((is.comp s contDiffAt_fst).prodMk (z.2.2.2.2.2 r))
  have ⟨a,b,c⟩:=raw_coefficients_smooth r (rawRankInput s) z.2.2.1
  exact ⟨a.comp s input,fun i=>(b i).comp s input,fun i j=>(c i j).comp s input⟩

theorem canonical_section_two_symbol {p:ℕ}[NeZero p](P:RowLaw p){κ K η a M:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)
    (ac:a∈Icc η (1-η))(std:standardRows P)(sp:spectralBounds P κ K)(mom:momentBound P 4 M):
    sectionTwoSymbol P a=familySymbol (rawFamily0 p) (rawFamily4 p) (rawFamily33 p) P a:=by
  let A:=canonicalFactor P
  let R:=Matrix.of (correl P)
  have sy:R.transpose=R:=by ext i j;change (∫x:Vec p,x j*x i ∂(P:Measure (Vec p)))=∫x:Vec p,x i*x j ∂(P:Measure (Vec p));exact integral_congr_ae (ae_of_all _ (fun x=>mul_comm ..))
  have spec:spectrum R κ K:=by intro v;simpa only [GaussianOrthant.bil,mul_assoc] using sp v
  have fac:A*A.transpose=R:=gram_factorOf R (ps_of_spectrum R sy kp.le spec)
  have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact (std i).2
  have z:=gram_correlation_chart kp Kp ep ac A dg (show spectrum (A*A.transpose) κ K by rw [fac];exact spec)
  rw [fac] at z
  have e:=genuine_raw_cube_coefficient P std mom A R⁻¹ (by rw [fac];exact z.1) z.2.2.1 z.2.2.2.1
  change signedCoefficient P A (GrowingGaussian.cube (factorRadius A a)) 4 2=_
  rw [e]
  simp only [familySymbol,rawFamily0,rawFamily4,rawFamily33,rawRankInput,show scatterRadius p (correl P,a)=factorRadius A a from z.2.2.2.2.1]
  rfl

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.spectral_raw_symbol
#print axioms SelfNormalized.EmpiricalPrepivot.canonical_section_two_symbol
