import FiniteGaussianKernel
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 2300
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
abbrev RawRow(p:ℕ):=Vec p × Entries p × Tensor p 3 × Tensor p 4
abbrev PairRow(p:ℕ):=RawRow p × RawRow p
abbrev PathDomain(p:ℕ):=((ℝ×PairRow p)×ℝ)×ℝ
def anchor {p:ℕ}(xy:PairRow p):PathDomain p:=(((0,xy),0),0)
def firstRow {p:ℕ}(w:PathDomain p):RawRow p:=w.1.1.2.1
def secondRow {p:ℕ}(w:PathDomain p):RawRow p:=w.1.1.2.2
def remainderScale {p:ℕ}(j:ℝ)(w:PathDomain p):ℝ:=1-j*w.1.1.1
def totalMark {p:ℕ}(j:ℝ)(R:Entries p)(w:PathDomain p):Axes p:=
  (w.1.1.1,(remainderScale j w) • R+w.1.2^2 • (firstRow w).2.1+w.2^2 • (secondRow w).2.1,
  w.1.2^3 • (firstRow w).2.2.1+w.2^3 • (secondRow w).2.2.1,
  w.1.2^4 • (firstRow w).2.2.2+w.2^4 • (secondRow w).2.2.2)
def pathMean {p:ℕ}(j:ℝ)(R:Entries p)(w:PathDomain p):Vec p:=
  fun i=>(w.1.2*(firstRow w).1 i+w.2*(secondRow w).1 i)/sqrt ((totalMark j R w).2.1 i i)
def pathQ {p:ℕ}(j:ℝ)(R H:Entries p)(w:PathDomain p):Entries p:=
  fun a b=>sqrt ((totalMark j R w).2.1 a a)*H a b*sqrt ((totalMark j R w).2.1 b b)/(remainderScale j w)
theorem anchor_marks {p:ℕ}(j:ℝ)(R:Entries p)(xy:PairRow p):totalMark j R (anchor xy)=baseAxes R:=by simp [totalMark,remainderScale,anchor,baseAxes]
theorem marks_polynomial {p r:ℕ}(j:ℝ)(R:Entries p):ContDiff ℝ r (totalMark j R):=by
  have z:ContDiff ℝ r (fun w:PathDomain p=>w.1.1.1) := (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
  have x:ContDiff ℝ r (fun w:PathDomain p=>w.1.2) := (contDiff_snd.comp contDiff_fst)
  have y:ContDiff ℝ r (fun w:PathDomain p=>w.2) := contDiff_snd
  have a:ContDiff ℝ r (fun w:PathDomain p=>w.1.1.2.1.2.1) := (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))
  have b:ContDiff ℝ r (fun w:PathDomain p=>w.1.1.2.2.2.1) := (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))
  have c:ContDiff ℝ r (fun w:PathDomain p=>w.1.1.2.1.2.2.1) := (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))))
  have d:ContDiff ℝ r (fun w:PathDomain p=>w.1.1.2.2.2.2.1) := (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))))
  have e:ContDiff ℝ r (fun w:PathDomain p=>w.1.1.2.1.2.2.2) := (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))))
  have f:ContDiff ℝ r (fun w:PathDomain p=>w.1.1.2.2.2.2.2) := (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))))
  unfold totalMark remainderScale firstRow secondRow
  exact z.prodMk ((((contDiff_const.sub (contDiff_const.mul z)).smul contDiff_const).add ((x.pow 2).smul a) |>.add ((y.pow 2).smul b)).prodMk
    ((((x.pow 3).smul c).add ((y.pow 3).smul d)).prodMk (((x.pow 4).smul e).add ((y.pow 4).smul f))))
theorem reference_parameter_regular {p r:ℕ}(j:ℝ)(R H:Entries p)(pos:∀i,0<R i i)(xy:PairRow p):
    ContDiffAt ℝ r (pathQ j R H) (anchor xy) ∧ ContDiffAt ℝ r (pathMean j R) (anchor xy):=by
  let b:=anchor xy
  have d(i:Fin p):ContDiffAt ℝ r (fun w=>sqrt ((totalMark j R w).2.1 i i)) b:=by
    have sd:ContDiff ℝ r (fun m:Axes p=>m.2.1 i i):=(contDiff_apply ℝ ℝ i).comp ((contDiff_apply ℝ (Vec p) i).comp (contDiff_fst.comp contDiff_snd))
    exact ((sd.comp (marks_polynomial j R)).contDiffAt).sqrt (by simpa [b,anchor_marks,baseAxes] using (pos i).ne')
  have v:ContDiff ℝ r (remainderScale (p:=p) j):=contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)))
  constructor
  · apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro l
    exact ((((d i).mul contDiffAt_const).mul (d l)).div v.contDiffAt (by simp [b,anchor,remainderScale]))
  · apply contDiffAt_pi.mpr;intro i
    have e:ContDiff ℝ r (fun w:PathDomain p=>w.1.2*(firstRow w).1 i+w.2*(secondRow w).1 i):=((contDiff_snd.comp contDiff_fst).mul ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))).add (contDiff_snd.mul ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))))
    exact e.contDiffAt.div (d i) (by simpa [b,anchor_marks,baseAxes] using (sqrt_pos.mpr (pos i)).ne')

theorem reference_precision_base {p:ℕ}(j:ℝ)(R H:Entries p)(diag:∀i,R i i=1)(xy:PairRow p):
    pathQ j R H (anchor xy)=H:=by funext i l;unfold pathQ;rw [anchor_marks];simp [baseAxes,diag,remainderScale,anchor]

def referenceOrdinate {p:ℕ}(j:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(w:PathDomain p):ℝ:=
  ∫y in fittedRegion (physicalFit q a k0 k g) C (totalMark j R w),gaussianKernel (pathQ j R H w) (pathMean j R w) y

end SelfNormalized.CubeDensityChart
