import RankRetainedEndpoint
import NativeLeadingIntegrability
import GlobalScatterQuantile
import FiniteCenterIdentity
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification EmpiricalGaussian CubeDensityChart EmpiricalCube CubeTensorMoments
open EmpiricalPrice (spectralClass spectralClass_compact gram_factorOf factorOf ps_of_spectrum)
open PolynomialBandShift (Frame)
set_option maxRecDepth 1800

def nuisanceClass (p:ℕ)(κ K η:ℝ):Set (Nuisance p):=bareNuisance '' spectralClass p κ K η 1

theorem spectral_gram_data {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η){s:FisherState p}
    (hs:s∈spectralClass p κ K η 1):
    let R:=Matrix.of s.1
    let A:=factorOf R
    A*A.transpose=R ∧ (Matrix.of (invEntries s.1))*(A*A.transpose)=1 ∧ spectrum (A*A.transpose) κ K ∧
    0<R.det ∧ 0<Matrix.det (invEntries s.1) ∧ 0<scatterRadius p s ∧ scatterRadius p s=factorRadius A s.2:=by
  let R:=Matrix.of s.1;let A:=factorOf R
  have sym:R.transpose=R:=by ext i j;exact hs.2.2.1 j i
  have fac:A*A.transpose=R:=gram_factorOf R (ps_of_spectrum R sym kp.le hs.2.2.2.2)
  have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact hs.2.2.2.1 i
  have sp:spectrum (A*A.transpose) κ K:=fac ▸ hs.2.2.2.2
  have z:=gram_correlation_chart kp Kp ep hs.2.1 A dg sp
  rw [fac] at z
  refine ⟨fac,?_,sp,z.2.1,z.2.2.1,?_,z.2.2.2.2.1⟩
  · rw [fac];exact z.1
  · exact z.2.2.2.2.1.symm ▸ z.2.2.2.1

theorem nuisance_class_compact {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η):
    IsCompact (nuisanceClass p κ K η):=by
  apply (spectralClass_compact ..).image_of_continuousOn
  intro s hs
  have z:=spectral_gram_data kp Kp ep hs
  have cont:ContDiffAt ℝ 1 bareNuisance s:=
    contDiffAt_fst.prodMk (((inv_smooth 1 z.2.2.2.1.ne').comp s contDiffAt_fst).prodMk contDiffAt_snd)
  exact cont.continuousAt.continuousWithinAt

theorem nuisance_class_data {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η){e:Nuisance p}
    (he:e∈nuisanceClass p κ K η):
    (e.1,e.2.2)∈spectralClass p κ K η 1 ∧ (∀i,e.1 i i=1) ∧ 0<Matrix.det e.2.1 ∧
    η/2<e.2.2 ∧ e.2.2<1-η/2 ∧ 0<scatterRadius p (e.1,e.2.2) ∧
    ∃A:Mat p,A*A.transpose=Matrix.of e.1 ∧ (Matrix.of e.2.1)*(A*A.transpose)=1 ∧ spectrum (A*A.transpose) κ K:=by
  obtain ⟨s,hs,rfl⟩:=he
  have z:=spectral_gram_data kp Kp ep hs
  exact ⟨hs,hs.2.2.2.1,z.2.2.2.2.1,(half_lt_self ep).trans_le hs.2.1.1,by change s.2<1-η/2;linarith only [hs.2.1.2,ep],z.2.2.2.2.2.1,
    factorOf (Matrix.of s.1),z.1,z.2.1,z.2.2.1⟩

theorem canonical_nuisance {p:ℕ}[NeZero p](P:RowLaw p){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(ac:a∈Icc η (1-η))
    (std:standardRows P)(sp:spectralBounds P κ K):
    let A:=canonicalFactor P
    let R:Entries p:=correl P
    (R,a)∈spectralClass p κ K η 1 ∧ (bareNuisance (R,a))∈nuisanceClass p κ K η ∧
    A*A.transpose=correl P ∧ (∀i,(A*A.transpose) i i=1) ∧ Matrix.of (invEntries R)*(A*A.transpose)=1 ∧
    0<Matrix.det (invEntries R) ∧ scatterRadius p (R,a)=factorRadius A a:=by
  let R:Entries p:=correl P
  have line:=std_spectral_levels (η:=2*η) P kp (by positivity) std sp
  rw [show 2*η/2=η by ring] at line
  have hs:(R,a)∈spectralClass p κ K η 1:=line a ac
  have z:=spectral_gram_data kp Kp ep hs
  refine ⟨hs,⟨(R,a),hs,rfl⟩,z.1,?_,z.2.1,z.2.2.2.2.1,z.2.2.2.2.2.2⟩
  intro i;change (factorOf (Matrix.of R)*(factorOf (Matrix.of R)).transpose) i i=1
  rw [z.1];exact (std i).2
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.canonical_nuisance
