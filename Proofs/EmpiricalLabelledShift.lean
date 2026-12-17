import EmpiricalShiftIntegral
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped FourierTransform BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary

/-- All shifts and all Borel sets share the same derivative bound; the normalized
heat density itself is obtained by a fixed spatial and mass scaling (labelled_heat). -/
theorem labelled_shift {p:ℕ}[NeZero p](r G:ℕ)(g:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B):
    ∃C:ℝ, ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^5→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^5→‖charFun μ w‖≤ρ)→
      let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^4)
      let f:=𝓕 (fun t=>∏i,charFun (ν i) t)
      ∀A:Set (EV p), ContDiff ℝ (r:ℕ) (shiftIntegral A f) ∧
      ∀v:EV p, ‖iteratedFDeriv ℝ r (shiftIntegral A f) v‖≤C:=by
  choose U up pos0 using fun (j:ℕ)=>labelled_pointwise (p:=p) j 0 G (by omega) bp rp rr ap zp B0
  choose V vp posK using fun (j:ℕ)=>labelled_pointwise (p:=p) j (p+1) G g bp rp rr ap zp B0
  obtain ⟨L,hL⟩:=labelled_L1 (p:=p) r G g bp rp rr ap zp B0
  obtain ⟨_,hsm⟩:=labelled_L1 (p:=p) (r+1) G g bp rp rr ap zp B0
  refine ⟨L,?_⟩
  intro n m μ inst h hp hs mlo mhi Db supp cent gap ν f A
  let K:=p+1
  let W(j:ℕ):=(2:ℝ)^K*max (U j) (V j)
  have wp(j:ℕ):0≤W j:=mul_nonneg (by positivity) ((up _).trans (le_max_left _ _))
  have con:ContDiff ℝ ((r+1:ℕ):ℕ) f:=(hsm n m μ hp hs mlo mhi Db supp cent gap).1
  have B'(j:ℕ)(w:EV p):(1+‖w‖)^K*‖iteratedFDeriv ℝ j f w‖≤W j:=by
    have b0:=pos0 j n m μ hp hs mlo mhi Db supp cent gap w
    simp only [pow_zero,one_mul] at b0
    have bK:=posK j n m μ hp hs mlo mhi Db supp cent gap w
    rcases le_total ‖w‖ 1 with lo|lo
    · apply (mul_le_mul (pow_le_pow_left₀ (by positivity:0≤1+‖w‖) (by linarith:1+‖w‖≤2) K) b0 (norm_nonneg _) (by positivity)).trans
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have ab:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity:0≤1+‖w‖) (by linarith:1+‖w‖≤2*‖w‖) K) (norm_nonneg (iteratedFDeriv ℝ j f w))
      rw [mul_pow,mul_assoc] at ab;apply ab.trans
      exact mul_le_mul_of_nonneg_left (bK.trans (le_max_right _ _)) (by positivity)
  refine ⟨(shift_all (Nat.lt_succ_self p) A con W (fun j _=>wp j) (fun j _=>B' j)).1,?_⟩
  intro v
  exact (shift_norm (Nat.lt_succ_self p) A con W (fun j _=>wp j) (fun j _=>B' j) v).trans (hL n m μ hp hs mlo mhi Db supp cent gap).2.2

end SelfNormalized.EmpiricalOrdinary
