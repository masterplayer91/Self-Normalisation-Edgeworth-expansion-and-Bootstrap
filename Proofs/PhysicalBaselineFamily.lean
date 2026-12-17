import BaselineMarks
open Real Filter Set MeasureTheory Metric Function Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
abbrev BasePar:=((ℝ×ℝ)×ℝ)
def baseFamily {p:ℕ}(R H:Entries p)(a C:ℝ)(q:Entries p×ℝ→ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(w:BasePar):ℝ:=
  ∫y in fittedRegion (fun s=>q (bareLevel R a k0 k g s)) C w,gaussianKernel H 0 y

theorem baseline_family_smooth {p:ℕ}(R H:Entries (p+1))(a C:ℝ)(q:Entries (p+1)×ℝ→ℝ)
    (k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))(qs:ContDiff ℝ 2 q)(ks:ContDiff ℝ 2 k0)
    (ls:∀i,ContDiff ℝ 2 (fun S=>k S i))(gs:∀i j,ContDiff ℝ 2 (fun S=>g S i j))
    (qp:0<q (R,a))(qc:q (R,a)<C):
    ContDiffAt ℝ 2 (baseFamily R H a C q k0 k g) ((0,0),0):=by
  let W:=BasePar×Vec (p+1)
  let z:=fun w:W=>w.1.1.1
  let v:=fun w:W=>w.1.1.2
  let t:=fun w:W=>w.1.2
  let S:=fun w:W=>covMark (bareAxes R (z w),w.2)
  have Z:ContDiff ℝ 2 z:=contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have V:ContDiff ℝ 2 v:=contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have T:ContDiff ℝ 2 t:=contDiff_snd.comp contDiff_fst
  have U(i:Fin (p+1)):ContDiff ℝ 2 (fun w:W=>rootU R w.2 i):=contDiff_const.mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
  have Sreg:ContDiff ℝ 2 S:=by
    apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
    exact contDiff_const.sub ((Z.mul (U i)).mul (U j))
  have u3(i:Slots (p+1) 3):ContDiff ℝ 2 (fun w:W=>bare3 R (z w) w.2 i):=by
    unfold bare3;dsimp only
    repeat' first | apply U | apply Z | apply ContDiff.neg | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | exact contDiff_const
  have u4(i:Slots (p+1) 4):ContDiff ℝ 2 (fun w:W=>bare4 R (z w) w.2 i):=by
    unfold bare4;dsimp only
    repeat' first | apply U | apply Z | apply ContDiff.neg | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | exact contDiff_const
  have L:ContDiff ℝ 2 (fun w:W=>lin (k (S w)) (bare4 R (z w) w.2)):=ContDiff.sum (fun i _=>((ls i).comp Sreg).mul (u4 i))
  have B:ContDiff ℝ 2 (fun w:W=>CubeTensorMoments.bil (g (S w)) (bare3 R (z w) w.2) (bare3 R (z w) w.2)):=
    ContDiff.sum (fun i _=>ContDiff.sum (fun j _=>((((gs i j).comp Sreg).mul (u3 i)).mul (u3 j))))
  have f:ContDiff ℝ 2 (fun w:W=>q (bareLevel R a k0 k g w)):=
    qs.comp (Sreg.prodMk ((contDiff_const.add (V.mul (ks.comp Sreg))).add (T.mul (L.add B))))
  unfold baseFamily
  apply native_cube_smooth p 2 (by decide) _ f.continuous.measurable (fun w:Vec (p+1)×BasePar=>gaussianKernel H 0 w.1) (fun _=>kernel_continuous H 0) ((0,0),0) qp qc
  · intro y
    have eq:covMark (bareAxes R 0,y)=R:=by funext i j;simp [covMark,bareAxes]
    change q (bareLevel R a k0 k g (((0,0),0),y))=q (R,a)
    simp [bareLevel,eq]
  · intro _ _;exact f.contDiffAt
  · intro y
    have fixed:ContDiff ℝ 2 (fun u:Vec (p+1)=>gaussianKernel H 0 u):=by
      unfold gaussianKernel shape GaussianOrthant.bil
      have e(i:Fin (p+1)):ContDiff ℝ 2 (fun u:Vec (p+1)=> (u-0) i):=by simpa using (contDiff_apply ℝ ℝ i)
      exact contDiff_const.mul (((ContDiff.sum (fun i _=>ContDiff.sum (fun j _=>(e i).mul (contDiff_const.mul (e j))))).neg.div_const (2:ℝ)).exp)
    exact (fixed.comp contDiff_fst).contDiffAt

theorem base_family_transport {p:ℕ}(R H:Entries p)(a C:ℝ)(q:Entries p×ℝ→ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(z:ℝ):
    baseFamily R H a C q k0 k g ((z,z),z^2)=∫y in fittedRegion (physicalFit q a k0 k g) C (bareAxes R z),gaussianKernel H 0 y:=by
  unfold baseFamily
  suffices e:fittedRegion (fun s=>q (bareLevel R a k0 k g s)) C ((z,z),z^2)=fittedRegion (physicalFit q a k0 k g) C (bareAxes R z) by rw [e]
  ext y
  change (‖y‖≤min C (q (_, (bareLevel R a k0 k g (((z,z),z^2),y)).2))) ↔ _
  rw [bare_diagonal];rfl
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.baseline_family_smooth
