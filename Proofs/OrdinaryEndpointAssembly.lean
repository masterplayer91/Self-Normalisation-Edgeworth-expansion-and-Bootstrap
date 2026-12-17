import OrdinaryFoldEndpoint
import OrdinaryOuterLinear
open MeasureTheory Set Real
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary

theorem endpoint_from_linear (p:ℕ)[NeZero p]{M κ K η U V:ℝ}
    (M0:0≤M)(kp:0<κ)(Kp:0<K)(ep:0<η)(el:η≤1/2)(U0:0≤U)(V0:0≤V)
    (out:outerLinear (p:=p) η M κ K U)(fit:conditionalLinear (p:=p) η M κ K V):
    thirdMomentRate p η M κ K:=by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    obtain ⟨C,Cp,fold⟩:=fold_endpoint p M0 kp Kp ep el U0 V0 out fit
    refine ⟨max C 1,Cp.trans_le (le_max_left ..),?_⟩
    intro n inst P std mom spec
    unfold uniformError;apply csSup_le
    · exact (Set.nonempty_Icc.mpr (by linarith)).image _
    rintro _ ⟨a,aI,rfl⟩
    have pos:0<n:=NeZero.pos n
    by_cases one:n=1
    · let μ:=(P:Measure (Vec (p+1)));letI:IsProbabilityMeasure μ:=P.2
      let S:=Measure.pi (fun _:Fin n=>μ)
      letI:IsProbabilityMeasure S:=Measure.pi.instIsProbabilityMeasure _
      have lo:0≤coverage P (empiricalSingle (n:=n) .upper) a:=measureReal_nonneg (μ:=S) (s:=_)
      have hi:coverage P (empiricalSingle (n:=n) .upper) a≤1:=measureReal_le_one (μ:=S) (s:=_)
      have b:|coverage P (empiricalSingle (n:=n) .upper) a-a|≤1:=abs_le.mpr ⟨by linarith only [lo,aI.2,ep],by linarith only [hi,aI.1,ep]⟩
      apply b.trans;change _≤max C 1/sqrt (n:ℝ);rw [one];simpa using le_max_right C 1
    · obtain ⟨m,k,eqn,mp,kp',mratio,kratio⟩:∃m k:ℕ,n=m+k ∧ 0<m ∧ 0<k ∧ n≤3*m ∧ n≤3*k:=
        ⟨n/2,n-n/2,by omega,by omega,by omega,by omega,by omega⟩
      subst n
      let h:=(sqrt ((m+k:ℕ):ℝ))⁻¹
      have np:0<((m+k:ℕ):ℝ):=by exact_mod_cast pos
      have hs:((m+k:ℕ):ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
      have ratio(s:ℕ)(u:m+k≤3*s):1/3≤(s:ℝ)*h^2:=by
        have b:((m+k:ℕ):ℝ)≤3*(s:ℝ):=by exact_mod_cast u
        nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg h),hs]
      have H:=fold P std mom spec mp kp' (ratio m mratio) (ratio k kratio) a aI
      change |coverage P (empiricalSingle (n:=m+k) .upper) a-a|≤max C 1/sqrt ((m+k:ℕ):ℝ)
      rw [div_eq_mul_inv];exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (sqrt_nonneg _)))

/-- Every step of the coverage comparison apart from the conditional
linear-orthant estimate uses only the primitive standardization, moment and
spectral assumptions. -/
theorem endpoint_from_conditional (p:ℕ)[NeZero p]{M κ K η V:ℝ}
    (M0:0≤M)(kp:0<κ)(Kp:0<K)(ep:0<η)(el:η≤1/2)(V0:0≤V)
    (fit:conditionalLinear (p:=p) η M κ K V):thirdMomentRate p η M κ K:=by
  obtain ⟨U,Up,out⟩:=outer_linear_primitive p ep el M0 kp Kp
  exact endpoint_from_linear p M0 kp Kp ep el Up.le V0 out fit
end SelfNormalized.OrdinaryCLT
#print axioms SelfNormalized.OrdinaryCLT.endpoint_from_conditional
