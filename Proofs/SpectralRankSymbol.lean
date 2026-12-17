import CanonicalRankSymbol
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalPrice
open GrowingGaussian
set_option maxHeartbeats 700000

/-- The family's local differentiability needs only a positive definite
correlation matrix and an interior level; all derivative orders are available. -/
theorem spectral_rank_symbol {p}(r:ℕ){κ Λ η B:ℝ}(kp:0<κ)(lp:0<Λ)(ep:0<η)(s:FisherState (p+1))
    (hs:s∈spectralClass (p+1) κ Λ η B):
    ContDiffAt ℝ r universalScalar s ∧ (∀i,ContDiffAt ℝ r (fun u=>universalFourth u i) s) ∧
    (∀i j,ContDiffAt ℝ r (fun u=>universalPair u i j) s):=by
  rcases hs with ⟨_,ha,sy,dg,sp⟩
  let R:=Matrix.of s.1
  let A:=factorOf R
  have sT:R.transpose=R:=Matrix.ext (fun i j=>sy j i)
  have g:gram A=R:=gram_factorOf R (ps_of_spectrum R sT kp.le sp)
  have gram:A*A.transpose=R:=g
  have d0(i):0<s.1 i i:=by rw [dg];norm_num
  have corr:A*A.transpose=Matrix.of (corrEntries s.1):=by
    rw [gram];ext i j;change s.1 i j=s.1 i j/(sqrt (s.1 i i)*sqrt (s.1 j j));simp [dg]
  have spA:spectrum (A*A.transpose) κ Λ:=gram ▸ sp
  have dgA(i):(A*A.transpose) i i=1:=by rw [gram];exact dg i
  have ap:=ep.trans_le ha.1
  obtain ⟨sm,eq⟩:=scatter_smooth_gaussian p (r+6) (by omega) A s.1 d0 corr kp lp ep ap ha.2 spA
  obtain ⟨q,qr,qeq⟩:=global_germ sm
  have qp:0<q s:=by rw [qeq.eq_of_nhds,eq];exact positive_factor_radius p A dgA ep ap ha.2
  obtain ⟨iv,_,_,_⟩:=GaussianOrthant.covariance_precision_bounds R sy kp lp (fun x=>(sp x).1) (fun x=>(sp x).2)
  have dh:=congrArg Matrix.det iv
  simp only [Matrix.det_mul,Matrix.det_one] at dh
  have dR:R.det≠0:=by intro e;rw [e,mul_zero] at dh;exact zero_ne_one dh
  have detR:0<R.det:=by
    apply lt_of_le_of_ne _ (Ne.symm dR)
    rw [←gram,Matrix.det_mul,Matrix.det_transpose];exact mul_self_nonneg _
  have inv:0<Matrix.det (invEntries s.1):=by
    change 0<R⁻¹.det
    exact pos_of_mul_pos_left (show 0<R⁻¹.det*R.det by rw [dh];norm_num) detR.le
  exact canonical_rank_smooth r (1+q s) q s dR dg inv qr.continuous qr.contDiffAt qp (by linarith) qeq
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.spectral_rank_symbol
