import FrozenNativeExpansion
import AdmissibleNuisance
open MeasureTheory Real Set Filter
open scoped ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification EmpiricalGaussian CubeDensityChart EmpiricalCube
open EmpiricalPrice (spectralClass spectralClass_compact)

def frozenNuisanceClass (p:ℕ)(κ K η:ℝ):Set (Nuisance p):=
  (fun s:Entries p×ℝ=>(s.1,invEntries s.1,scatterRadius p s)) '' spectralClass p κ K η 1

theorem frozen_nuisance_compact {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η):
    IsCompact (frozenNuisanceClass p κ K η):=by
  obtain ⟨q,O,c,C,R,cp,_,op,inc,eq,qd,bd,_,_⟩:=global_scatter_quantile (p:=p) (B:=1) 1 kp Kp ep
  have qc:ContinuousOn (scatterRadius p) (spectralClass p κ K η 1):=
    qd.continuous.continuousOn.congr fun _ hs=>(eq (inc hs)).symm
  apply (spectralClass_compact ..).image_of_continuousOn
  apply continuous_fst.continuousOn.prodMk;apply ContinuousOn.prodMk _ qc
  intro s hs
  have z:=spectral_gram_data kp Kp ep hs
  exact ((inv_smooth 1 z.2.2.2.1.ne').continuousAt.comp continuous_fst.continuousAt).continuousWithinAt

theorem frozen_nuisance_data {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η){e:Nuisance p}
    (he:e∈frozenNuisanceClass p κ K η):
    (e.1,e.2.2)∈frozenRadiusClass p κ K η ∧ (∀i,e.1 i i=1) ∧ 0<Matrix.det e.2.1 ∧ 0<e.2.2 ∧
      e.2.2≤sqrt ((p:ℝ)/η):=by
  obtain ⟨s,hs,rfl⟩:=he
  have z:=spectral_gram_data kp Kp ep hs
  refine ⟨⟨s,hs,rfl⟩,hs.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,?_⟩
  rw [show (s.1,invEntries s.1,scatterRadius p s).2.2 = _ from z.2.2.2.2.2.2]
  apply (gaussian_cube_level _ (fun i=>by rw [z.1];exact hs.2.2.2.1 i) ep (ep.trans_le hs.2.1.1) hs.2.1.2).2.2.1

theorem frozen_canonical_nuisance {p:ℕ}[NeZero p](P:RowLaw p){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)
    (std:standardRows P)(sp:spectralBounds P κ K)(ac:a∈Icc η (1-η)):
    let A:=canonicalFactor P
    (correl P,invEntries (correl P),factorRadius A a)∈frozenNuisanceClass p κ K η:=by
  intro A
  obtain ⟨hs,_,_,_,_,_,q⟩:=canonical_nuisance P kp Kp ep ac std sp
  exact ⟨(correl P,a),hs,Prod.ext rfl (Prod.ext rfl q)⟩
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.frozen_nuisance_data
