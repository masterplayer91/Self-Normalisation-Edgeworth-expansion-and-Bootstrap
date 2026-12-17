import OrderedDerivatives

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.GrowingGaussian

/-- The denominator-cleared scale PDE gives this two-term recursion.
No exponential factor in the number of scale directions is necessary. -/
theorem close_scale_recursion (M:ℕ→ℕ→ℝ) {K B:ℝ} (hK:0≤K) (hB:1≤B)
    (base:∀j,M j 0≤K*(j.factorial:ℝ)*B^j)
    (step:∀a b,M a (b+1)≤((a:ℝ)/2+b)*M a b+(1/2)*M (a+2) b) (a b:ℕ) :
    M a b ≤ K*((a+2*b).factorial:ℝ)*B^(a+2*b) := by
  induction b generalizing a with
  | zero=>simpa using base a
  | succ b ih=>
    let d:=a+2*b
    have z:a+2*(b+1)=d+2:=by dsimp [d];omega
    have s:a+2+2*b=d+2:=by dsimp [d];omega
    have bd : (d:ℝ)*(d.factorial:ℝ) ≤ ((d+2).factorial:ℝ) := by
      exact_mod_cast (show d*d.factorial ≤ (d+2).factorial by
        rw [Nat.factorial_succ,Nat.factorial_succ]
        have h : d ≤ (d+2)*(d+1) := by nlinarith
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right d.factorial h)
    have pw : B^d ≤ B^(d+2) := pow_le_pow_right₀ hB (by omega)
    have pK : 0≤K*B^d := by positivity
    have pp : 0≤((d+2).factorial:ℝ)*K := by positivity
    have m:=mul_le_mul_of_nonneg_right bd pK
    have w:=mul_le_mul_of_nonneg_left pw pp
    have t:=mul_le_mul_of_nonneg_left (ih a) (show 0≤(a:ℝ)/2+b by positivity)
    have u:=mul_le_mul_of_nonneg_left (ih (a+2)) (by norm_num : (0:ℝ)≤1/2)
    rw [s] at u
    have dR: (d:ℝ) = (a:ℝ)+2*(b:ℝ) := by simp [d]
    have z0:a+2*b=d:=rfl
    rw [z0] at t
    nlinarith only [step a b,t,u,w,m,congrArg (fun y:ℝ=>y*((d.factorial:ℝ)*K*B^d)) dR,
      show K*((a+2*(b+1)).factorial:ℝ)*B^(a+2*(b+1))=K*((d+2).factorial:ℝ)*B^(d+2) by rw [z]]

/-- The identity used at each spatial point in the Gaussian scale PDE. -/
theorem score_contraction {p:ℕ} (R H:Matrix (Fin p) (Fin p) ℝ) (hRH:R*H=1)
    (x u:Fin p→ℝ) (j:Fin p) (k:ℝ) :
    let z:=H.mulVec x
    (1-(x j+u j)*z j)*k=
      -u j*(z j*k)-∑i,R j i*((z i*z j-H i j)*k) := by
  intro z
  have q : ∑i,R j i*z i=x j := by
    change R.mulVec (H.mulVec x) j=x j
    rw [Matrix.mulVec_mulVec,hRH,Matrix.one_mulVec]
  have h : ∑i,R j i*H i j=1 := by
    simpa [Matrix.mul_apply] using congrArg (fun A:Matrix (Fin p) (Fin p) ℝ=>A j j) hRH
  have expand (i:Fin p) : R j i*((z i*z j-H i j)*k)=(R j i*z i)*z j*k-(R j i*H i j)*k := by ring
  simp_rw [expand];rw [Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,q,h];ring

end SelfNormalized.GrowingGaussian
