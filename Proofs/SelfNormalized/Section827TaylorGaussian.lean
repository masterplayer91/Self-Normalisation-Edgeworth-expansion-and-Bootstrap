import SelfNormalized.Section827TaylorGaussGap
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
variable {n p m k:ℕ} {a b H T:ℝ}
    {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {x:Rows n p}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}


/-- The zeroth Fourier term is within the spatial smoothing budget of
the nominal level. The estimate allows a different width perturbation
at every face and only uses the width and cutoff at zero scatter. -/
theorem gaussian_box [NeZero n] [NeZero p]
    (q:KernelLaw n T w K) (tn:0≤T) (hn:0≤H)
    (hf:SmoothBand 4 k n H (boxProfile w χ ψ)) (one:χ 0=1)
    (close:∀i,|ψ 0 i-exactWidth x b 0 i|≤1/(n:ℝ)^2)
    (bp:0<b) (bu:b<1) (diag:∀j,1/2≤sampleScatter (normalizedRows x) j j):
    |(∫z,scatterWeight 4 n (boxProfile w χ ψ) z * gaussCF x z).re-b|≤
      (T+16*p)/(n:ℝ)^2:=by
  obtain ⟨i,e⟩:=gaussian_trial x hn hf
  rw [e,abs_le]
  let Y:=fun g=>(bandTrial 4 n (boxProfile w χ ψ) (gaussPlane x g)).re
  let d:=16*p*(1/(n:ℝ)^2)
  let ε:=T/(n:ℝ)^2
  have dn:0≤d:=by unfold d;positivity
  have en:0≤ε:=by unfold ε;positivity
  have eq:(T+16*p)/(n:ℝ)^2=ε+d:=by unfold ε d;ring
  have unit(g):Y g∈Icc (0:ℝ) 1:=gauss_trial_unit q one g
  rw [eq]
  change -(ε+d)≤(∫g,Y g ∂gaussRows n)-b ∧ (∫g,Y g ∂gaussRows n)-b≤ε+d
  constructor
  · by_cases l:0<b-d
    · obtain ⟨j,h⟩:=gaussian_face l (by linarith:b-d<1) diag
      have dom(g):faceTest x (b-d) g≤Y g+ε:=
        (box_squeeze (χ:=χ) q tn (gauss_outer l bu diag (by change d≤_;linarith) close g) one).2
      have k:(∫g,faceTest x (b-d) g ∂gaussRows n) ≤ ∫g,Y g+ε ∂gaussRows n:=
        integral_mono j (i.add (integrable_const _)) dom
      rw [h,integral_add i (integrable_const _),integral_const,
         measureReal_univ_eq_one,one_smul] at k
      linarith only [k]
    have hl:0≤∫g,Y g ∂gaussRows n:=integral_nonneg fun g=>(unit g).1
    linarith
  by_cases l:b+d<1
  · obtain ⟨j,h⟩:=gaussian_face (by linarith:0<b+d) l diag
    have dom(g):Y g≤faceTest x (b+d) g+ε:=
      (box_squeeze (χ:=χ) q tn (gauss_inner bp l diag (by change d≤_;linarith) close g) one).1
    have k:(∫g,Y g ∂gaussRows n)≤∫g,faceTest x (b+d) g+ε ∂gaussRows n:=
      integral_mono i (j.add (integrable_const _)) dom
    rw [integral_add j (integrable_const _),h,integral_const,
      measureReal_univ_eq_one,one_smul] at k
    linarith only [k]
  have hi:(∫g,Y g ∂gaussRows n)≤∫_g,(1:ℝ) ∂gaussRows n:=
    integral_mono i (integrable_const _) (fun g=>(unit g).2)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at hi
  linarith

#print axioms gaussian_box

end SelfNormalized.TwoRunBounds
end
