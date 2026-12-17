import PathPolynomials
import RowCoefficientScaling
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

def dilateRow {p:ℕ}(c:ℝ)(x:RawRow p):RawRow p:=
  (c • x.1,c^2 • x.2.1,c^3 • x.2.2.1,c^4 • x.2.2.2)
def dilatePair {p:ℕ}(c d:ℝ)(x:PairRow p):PairRow p:=(dilateRow c x.1,dilateRow d x.2)
def dilationA {p:ℕ}(z c d:ℝ)(v:PairRow p)(w:RowPlane):PathDomain p:=(((z,dilatePair c d v),w.1),w.2)
def dilationB {p:ℕ}(z c d:ℝ)(v:PairRow p)(w:RowPlane):PathDomain p:=(((z,v),c*w.1),d*w.2)

theorem marks_dilate {p:ℕ}(j z c d:ℝ)(R:Entries p)(v:PairRow p)(w:RowPlane):
    totalMark j R (dilationA z c d v w)=totalMark j R (dilationB z c d v w):=by
  simp only [totalMark,remainderScale,firstRow,secondRow,dilationA,dilationB,dilatePair,dilateRow,smul_smul,mul_pow]
  rw [mul_comm (w.1^2) (c^2),mul_comm (w.2^2) (d^2),mul_comm (w.1^3) (c^3),mul_comm (w.2^3) (d^3),
      mul_comm (w.1^4) (c^4),mul_comm (w.2^4) (d^4)]

theorem ordinate_dilate {p:ℕ}(j z c d:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(v:PairRow p)(w:RowPlane):
    referenceOrdinate j R H q a C k0 k g (dilationA z c d v w)=referenceOrdinate j R H q a C k0 k g (dilationB z c d v w):=by
  have mt:=marks_dilate j z c d R v w
  have prec:pathQ j R H (dilationA z c d v w)=pathQ j R H (dilationB z c d v w):=by unfold pathQ;rw [mt];rfl
  have mean:pathMean j R (dilationA z c d v w)=pathMean j R (dilationB z c d v w):=by
    unfold pathMean;rw [mt];funext i;congr 1
    simp only [dilationA,dilationB,firstRow,secondRow,dilatePair,dilateRow,Pi.smul_apply,smul_eq_mul];ring
  unfold referenceOrdinate;rw [mt,prec,mean]

/-- Converting the compact normalized-row omission bound into the raw
polynomial envelope costs cⁱdʲ exactly. This avoids requiring a fourth
moment per row in the two-cubic signed term. -/
theorem weighted_omission_window {p:ℕ}(i j:ℕ)(F:PathDomain p→ℝ)(K:Set (PairRow p))(hk:IsCompact K)
    (sf:∀v∈K,ContDiffAt ℝ (i+j+1:ℕ) F (anchor v))
    (scale:∀z c d v w,F (dilationA z c d v w)=F (dilationB z c d v w)):
    ∃B:ℝ,0≤B ∧ ∀ᶠ z:ℝ in 𝓝 0,∀v∈K,∀c d:ℝ,
      |paramRows i j F (z,dilatePair c d v)-paramRows i j F (0,dilatePair c d v)|≤B*|z| *|c|^i *|d|^j:=by
  obtain ⟨B,bp,dif⟩:=uniform_omission_variation i j K hk sf
  have good:∀ᶠ z:ℝ in 𝓝 0,∀v∈K,ContDiffAt ℝ (i+j:ℕ) F (((z,v),0),0):=by
    apply hk.eventually_forall_of_forall_eventually;intro v hv
    have t:Continuous (fun w:ℝ×PairRow p=>((w,(0:ℝ)),(0:ℝ))):=(continuous_id.prodMk continuous_const).prodMk continuous_const
    have nn:(↑(i+j:ℕ):WithTop ℕ∞) ≠ ∞:=by generalize (i+j:ℕ)=k;simp
    exact t.continuousAt.tendsto.eventually ((sf v hv).of_le (by exact_mod_cast (show i+j ≤ i+j+1 by omega)) |>.eventually nn)
  have sc(z:ℝ)(v:PairRow p)(sm:ContDiffAt ℝ (i+j:ℕ) F (((z,v),0),0))(c d:ℝ):
      paramRows i j F (z,dilatePair c d v)=c^i*d^j*paramRows i j F (z,v):=by
    let f:=fun w:RowPlane=>F (((z,v),w.1),w.2)
    have arr:ContDiff ℝ (i+j:ℕ) (fun w:RowPlane=>(((z,v),w.1),w.2)):=(contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have s:ContDiffAt ℝ (i+j:ℕ) f 0:=ContDiffAt.comp (g:=F) (f:=fun w:RowPlane=>(((z,v),w.1),w.2)) 0 sm arr.contDiffAt
    exact (coefficient_congr i j (Eventually.of_forall (scale z c d v))).trans (coefficient_rescale i j f s c d)
  refine ⟨B,bp,?_⟩
  filter_upwards [good,dif] with z hz bd
  intro v hv c d
  rw [sc z v (hz v hv),sc 0 v ((sf v hv).of_le (by exact_mod_cast (show i+j ≤ i+j+1 by omega))),←mul_sub,abs_mul,abs_mul,abs_pow,abs_pow]
  have h:=(mul_le_mul_of_nonneg_left (bd v hv) (show 0≤|c|^i *|d|^j by positivity))
  linarith only [h]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.weighted_omission_window
