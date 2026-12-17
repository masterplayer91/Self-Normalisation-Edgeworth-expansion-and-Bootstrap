import GaussianCovarianceShift
import PriceVariation
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification EmpiricalGaussian ProjectedSandwich OperatorCylinder
open GaussianOrthant (bil)

/-- A spectral bound is required on the original covariance only. Far or
singular fitted covariances are covered by the probability bound 1. -/
theorem stable_gaussian_orthants (p:ℕ){κ K:ℝ}(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀(A D:Matrix (Fin p) (Fin p) ℝ),
    (∀i,(A*A.transpose) i i=1)→spectrum (A*A.transpose) κ K→
    ∀(e d:ℝ),0≤e→0≤d→(∀i j,|(D*D.transpose) i j-(A*A.transpose) i j|≤e)→
    ∀u t:Vec p,(∀i,|u i-t i|≤d)→|cdf (factorLaw D) u-cdf (factorLaw A) t|≤C*(e+d):=by
  let k:=κ/2;let L:=K+κ/2
  have sp:0<k:=half_pos kp
  have lp:0<L:=add_pos Kp (half_pos kp)
  let v:=4*mass p (L⁻¹/2)/(L⁻¹*mass p k⁻¹)
  have vp:0≤v:=by
    have ml:=mass_pos p (half_pos (inv_pos.mpr lp))
    have mk:=mass_pos p (inv_pos.mpr sp)
    dsimp only [v]; positivity
  let a:=v*((p:ℝ)^2*k⁻¹^2)
  let b:ℝ:=(p:ℝ)*(2*(sqrt (2*Real.pi))⁻¹)
  let m:ℝ:=(p:ℝ)^2/k
  have ap:0≤a:=by dsimp only [a];positivity
  have bp:0≤b:=by dsimp only [b];positivity
  have mp:0≤m:=by dsimp only [m];positivity
  let C:=1+a+b+m
  have cp:0<C:=by dsimp only [C];linarith
  refine ⟨C,cp,?_⟩
  intro A D diag sa e d ep dp close u t shift
  let R:=A*A.transpose;let S:=D*D.transpose
  by_cases small:(p:ℝ)^2*e≤k
  · have sR:spectrum R k L:=by
      intro x;have h:=sa x;have xp:0≤qsize x:=sum_nonneg (fun i _=>sq_nonneg _)
      constructor <;> dsimp only [k,L] <;> nlinarith only [h.1,h.2,mul_nonneg kp.le xp]
    have sS:spectrum S k L:=by
      intro x;have xp:0≤qsize x:=sum_nonneg (fun i _=>sq_nonneg _)
      have diff:=EmpiricalPrice.entry_form (S-R) close x
      have id:bil (S-R) x x=bil S x x-bil R x x:=by simp [bil,Matrix.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
      rw [id] at diff
      have de:=diff.trans (mul_le_mul_of_nonneg_right small xp)
      have h:=sa x;dsimp only [k] at de
      constructor <;> dsimp only [k,L] <;> nlinarith only [h.1,h.2,(abs_le.1 de).1,(abs_le.1 de).2]
    have q:=gaussian_covariance_shift A D diag sp lp sR sS ep dp close u t shift
    apply q.trans
    change v*((p:ℝ)^2*k⁻¹^2*e)+p*(2*(sqrt (2*Real.pi))⁻¹*d)≤C*(e+d)
    rw [show v*((p:ℝ)^2*k⁻¹^2*e)=a*e by dsimp only [a];ring,
        show (p:ℝ)*(2*(sqrt (2*Real.pi))⁻¹*d)=b*d by dsimp only [b];ring,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) ep)
      (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) dp)
  · have one:1≤m*e:=by
      dsimp only [m];rw [div_mul_eq_mul_div,le_div_iff₀ sp,one_mul];exact (lt_of_not_ge small).le
    have unit (Q:Measure (Vec p))[IsProbabilityMeasure Q](v:Vec p):0≤cdf Q v ∧ cdf Q v≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
    have ux:=unit (factorLaw D) u;have uy:=unit (factorLaw A) t
    have bd:|cdf (factorLaw D) u-cdf (factorLaw A) t|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
    apply bd.trans (one.trans ?_)
    exact (mul_le_mul_of_nonneg_right (show m≤C by dsimp only [C];linarith) ep).trans
      (mul_le_mul_of_nonneg_left (by linarith) cp.le)
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.stable_gaussian_orthants
