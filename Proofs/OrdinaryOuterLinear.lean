import PhysicalFaceBerry
import OrdinaryFitInterfaces
open MeasureTheory Set Real
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalPrice EmpiricalGaussian EmpiricalCalibration EmpiricalThird
open GrowingGaussian

/-- Unconditional control of the actual affine fitted-face event at every
central level, from primitive assumptions on the original, possibly atomic,
population. All constants precede the sample size and the row law. -/
theorem outer_linear_primitive (p:ℕ)[NeZero p]{η M κ K:ℝ}(ep:0<η)(el:η≤1/2)
    (mp:0≤M)(kp:0<κ)(Kp:0<K):∃V:ℝ,0<V ∧ outerLinear (p:=p) η M κ K V:=by
  cases p with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ p =>
    obtain ⟨r,C,B,rp,rb,cp,bp,ft⟩:=uniform_fitted_face p kp Kp ep el
    obtain ⟨V,vp,be⟩:=linearized_face_berry (p+1) kp Kp mp cp.le
    obtain ⟨_,_,atq⟩:=corr_critical p false ep el kp Kp
    refine ⟨V,vp,?_⟩
    intro n inst P std mom sp a ha
    obtain ⟨A,ga⟩:=population_factor P kp.le sp
    let R:=correl P
    let q:=upperScatterRadius (R,a)
    have dg(i):gram A i i=1:=by change (A*A.transpose) i i=1;rw [ga];exact (std i).2
    have sa:spectrum (gram A) κ K:=by change spectrum (A*A.transpose) κ K;rw [ga];exact scatter_cov_spectrum P sp
    have eq:gram A=Matrix.of (CubeDensityChart.corrEntries R):=by
      ext i j;change (A*A.transpose) i j=R i j/(sqrt (R i i)*sqrt (R j j));rw [ga]
      simp only [show R i i=1 from (std i).2,show R j j=1 from (std j).2,Real.sqrt_one,mul_one,div_one];rfl
    have pos(i):0<R i i:=by rw [show R i i=1 from (std i).2];norm_num
    have qt:q=critical A false a:=(scatterRadius_smooth 1 (by decide) A R pos eq kp Kp sa ep el ha).2
    have F:diagonalCdf A false q=a:=by rw [qt];exact (atq A A dg dg sa sa 0 le_rfl (fun i j=>by simp) a ha a ha).1
    have cf:∀j i k,|fitL R a j i k|≤C:=(ft (m:=1) (k:=0) P std mom sp (h:=1) (by norm_num) (by norm_num) a ha).1
    let h:=(sqrt (n:ℝ))⁻¹
    have n1:1≤n:=NeZero.one_le
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
    have h1:h≤1:=(inv_le_one₀ (sqrt_pos.mpr np)).2 (by simpa using sqrt_le_sqrt (by exact_mod_cast n1: (1:ℝ)≤n))
    have sc:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
    have bound:=be n n1 hp h1 sc P std mom sp A ga (fitL R a) cf (fun _=>q)
    change |linearCDF (n:=n) P (fitL R a) q-diagonalCdf A false q|≤V*h at bound
    rw [F] at bound;exact bound
end SelfNormalized.OrdinaryCLT
#print axioms SelfNormalized.OrdinaryCLT.outer_linear_primitive
