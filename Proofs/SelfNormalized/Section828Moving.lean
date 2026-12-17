import SelfNormalized.Section828Point
import SelfNormalized.Section828Shell

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1800000
variable {n p m : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

def movingGap (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ) (d₀:Rows n p)
    (f:Rows n p→ℝ) (r:ℝ) (x:Rows n p):ℝ:=
  trial (center d₀) (upper w χ d₀ (f x+r)) x -
    trial (center d₀) (lower w χ d₀ (f x-2*r)) x

theorem exact_mono (x d:Rows n p) (sp:0<s) (st:s≤t) (tu:t<1):
    exactWidth d s (shift d x) ≤ exactWidth d t (shift d x):=by
  have e:planeScatter d (0,shift d x)=sampleScatter (normalizedRows x):=by
    ext j k
    simp only [planeScatter,sampleScatter,shift,Matrix.of_apply,Pi.sub_apply,point_scatter]
    unfold scatterEntry
    ring
  have diag:=rankFactor_diag (normalizedRows x)
  let Z:=rankFactor (sampleScatter (normalizedRows x))
  obtain ⟨_,rn,_,eq⟩:=gaussian_cube_level Z diag (show 0<1-s by linarith) sp (by linarith)
  have le:factorRadius Z s≤factorRadius Z t:=
    (radiusCDF_le_iff Z diag (sp.trans_le st) tu rn).mp (eq.trans_le st)
  intro j
  simp only [exactWidth,movingWidth,e]
  exact mul_le_mul_of_nonneg_right le (sqrt_nonneg _)

theorem gap_nonneg (cor:Correlation (correl P) κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (hd:d₀∉badScatter P n D) (cut:∀v,2*D<‖v‖ → χ v=0)
    (q:KernelLaw n T w K) (clip:∀v,χ v∈Icc (0:ℝ) 1)
    {f:Rows n p→ℝ} (rn:0≤r) (x:Rows n p)
    (lo:f x-2*r ∈ Icc η (1-η)) (hi:f x+r∈ Icc η (1-η)):
    0≤movingGap w χ d₀ f r x:=by
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  let z:=point x+center d₀
  have sh:z.2=shift d₀ x:=by simp [z,center,shift,sub_eq_add_neg]
  rw [movingGap,sub_nonneg,lower,upper,trial,trial,box_identity q,box_identity q]
  by_cases e:2*D<‖z.2‖
  · rw [cut z.2 e,zero_mul,zero_mul]
  have bound:‖z.2‖≤3*D:=by linarith only [not_lt.mp e,dp]
  have u:inset n (chartWidth d₀ (f x-2*r)) z.2 ≤ outset n (chartWidth d₀ (f x+r)) z.2:=by
    intro j
    have a:=(cor.local_width kp up dp ds sm ep lo near bound j 1).2.2.2.1
    have b:=(cor.local_width kp up dp ds sm ep hi near bound j 1).2.2.2.1
    rw [inset,outset,a,b,sh]
    have le:=exact_mono x d₀ (ep.trans_le lo.1) (show f x-2*r≤f x+r by linarith)
      (by linarith [hi.2]) j
    exact (sub_le_self _ (by positivity)).trans (le.trans (le_add_of_nonneg_right (by positivity)))
  refine mul_le_mul_of_nonneg_left ?_ (clip _).1
  exact setIntegral_mono_set (q.shift _).1.integrableOn (ae_of_all _ fun _=>q.nn _)
    (ae_of_all _ fun _ hx=>Icc_subset_Icc (neg_le_neg u) u hx)
#print axioms gap_nonneg

end SelfNormalized.TwoRunBounds.Pop
end
