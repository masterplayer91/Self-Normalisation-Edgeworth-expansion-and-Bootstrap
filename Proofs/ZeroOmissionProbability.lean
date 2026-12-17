import OmittedRowPaths
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments

theorem cube_kernel_integral {p:ℕ}(H:Entries p)(v:Vec p){t:ℝ}(tp:0<t):
    (∫y in closedBall (0:Vec p) t,gaussianKernel H v y)=normalized p ((H,v),t):=by
  let S:=closedBall (0:Vec p) 1
  have sc:=(volume:Measure (Vec p)).setIntegral_comp_smul_of_pos (fun y=>shape H (y-v)) S tp
  have e:t • S=closedBall 0 t:=by dsimp [S];rw [_root_.smul_closedBall' tp.ne' (0:Vec p) 1];simp [Real.norm_eq_abs,abs_of_pos tp]
  simp only [e,Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,smul_eq_mul] at sc
  unfold gaussianKernel normalized;rw [integral_const_mul]
  change _ = t^p*sqrt (Matrix.det H)/standardMass p * ∫u in S,shape H (t • u-v)
  rw [sc]
  ring_nf
  rw [mul_assoc _ (t ^ p),←mul_pow,mul_inv_cancel₀ tp.ne',one_pow];simp only [sub_eq_add_neg,add_comm (-v)];ring

theorem marks_when_zero {p:ℕ}(T:Entries p)(U:Tensor p 3)(V:Tensor p 4)(y:Vec p):
    covMark ((0,T,U,V),y)=T ∧ cubicMark ((0,T,U,V),y)=U ∧ quarticMark ((0,T,U,V),y)=V:=by
  refine ⟨?_,?_,?_⟩
  · funext i j;simp [covMark]
  · funext i;simp [cubicMark]
  · funext i;simp [quarticMark]

def rawRadius {p:ℕ}(q:Entries p×ℝ→ℝ)(a:ℝ)(k:Fourth p)(g:Paired p)(T:Entries p)(U:Tensor p 3)(V:Tensor p 4):ℝ:=
  q (T,a+(lin (k T) V+CubeTensorMoments.bil (g T) U U))

theorem no_omission_region {p:ℕ}(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (T:Entries p)(U:Tensor p 3)(V:Tensor p 4):
    fittedRegion (physicalFit q a k0 k g) C (0,T,U,V)=closedBall 0 (min C (rawRadius q a k g T U V)):=by
  ext y;obtain ⟨s,t,v⟩:=marks_when_zero T U V y
  change (‖y‖≤min C _ ) ↔ _
  rw [mem_closedBall_zero_iff];unfold physicalFit levelOffset rawRadius
  rw [s,t,v];simp

theorem zero_ordinate_eq {p:ℕ}(j:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (v:PairRow p)(u:RowPlane):
    let w:PathDomain p:=(((0,v),u.1),u.2)
    let T:=totalMark j R w
    let rad:=min C (rawRadius q a k g T.2.1 T.2.2.1 T.2.2.2)
    0<rad → referenceOrdinate j R H q a C k0 k g w=normalized p ((pathQ j R H w,pathMean j R w),rad):=by
  intro w T rad positive
  change (∫y in fittedRegion (physicalFit q a k0 k g) C (0,T.2.1,T.2.2.1,T.2.2.2),gaussianKernel (pathQ j R H w) (pathMean j R w) y)=_
  rw [no_omission_region];exact cube_kernel_integral _ _ positive
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.zero_ordinate_eq
