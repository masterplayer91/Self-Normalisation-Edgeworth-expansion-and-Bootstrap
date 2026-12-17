import SelfNormalized.Section822RankSignedRegular

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



open Section811.Bridge

/-- Joint expansion at *signed* thresholds in bounded dimension. The lower
endpoint of this window may be negative. The Gaussian cube quantile s
sets only the weights used in the error budget. -/
theorem signed_two_pass4
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M)
    (N:ℕ) (Y L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → p≤N →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,0≤s → |s|≤Y → curve A s∈Icc η (1-η) →
    ∃W:Rows n p×Vec n→ℝ,Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
    ∀x w,∀t q:ℝ, |t|≤L*√(logSize n p) → |q|≤L*√(logSize n p) →
      |leftFit ν x t-fullFormula P A x t|+
      |leftFit ν (resample x w) q-fullFormula P A (resample x w) q| ≤ W (x,w):=by
  obtain ⟨v,hv⟩:=wt.2.2.exists
  have bn:0≤B:=(abs_nonneg _).trans hv
  let a:ℝ:=(1/2)/4/(B+1)
  have ap:0<a:=by unfold a;positivity
  have au:a≤1/2:=by unfold a;rw [div_le_iff₀ (by positivity)];linarith
  have bp:(0:ℝ)<1/2:=by norm_num
  have sc:a*(B+1)≤(1/2)/4:=(div_mul_cancel₀ _ (show B+1≠0 by positivity)).le
  have bu:(1:ℝ)/2≤1:=by norm_num
  obtain ⟨D,δ,R₀,Q₀,R,Q,dp,dpos,r₀,q₀,rp,qp,reg⟩:=
    signed_regular (U:=U) N wt kp mn bp le_rfl ap au sc
  obtain ⟨e₀,z₀,w₀,V₀,T₀,d₀,i₀,j₀,l₀,orig⟩:=
    signed_kernel (M:=M) r₀ q₀ wt match3 kp up cp gap ap (au.trans bu) Y L
  obtain ⟨e,z,w,V,T,d,i,j,l,refit⟩:=
    signed_kernel (M:=M+B^4*M) rp qp wt match3 (show 0<κ/4 by positivity)
      up cp gap bp bu Y L
  let H:=totalCost M U η z₀ 1 + 2*totalCost M U η w₀ V₀ + T₀
  obtain ⟨K,kp₁,h⟩:=refit_envelope (κ:=κ) wt mn up ep i j l V
  let ε:=min (min δ e₀) (min e (exp (-(N:ℝ))))
  have εp:0<ε:=lt_min (lt_min dpos d₀) (lt_min d (exp_pos _))
  let J:=1+|H|+K
  have jp:0<J:=by unfold J;positivity
  refine ⟨4*(D+J)+2/ε^2,by positivity,?_⟩
  intro n p _ _ P A data dim fac s sn sy cent
  have rn:0≤logSize n p^3/n:=by rw [←rate_squared];positivity
  by_cases sm:rate n p≤ε
  · obtain ⟨⟨sδ,st⟩,sq,sm'⟩:=show (rate n p≤δ ∧ rate n p≤e₀) ∧
        rate n p≤e ∧ rate n p≤exp (-(N:ℝ)) from by simpa only [ε,le_min_iff] using sm
    have m:=finite_order dim sm'
    have f:=envelope_charge (n:=n) (V:=V₀) data mn up fac ep eu cent i₀ j₀ l₀
    have g:=h n p P A data fac s cent
    have z':=((lift_charge (sample ν n) f).add g)
    have y:Charge ((sample P n).prod (sample ν n))
      (fun z'=>envelopeCost n P A s z₀ w₀ V₀ T₀ z'.1+
          envelopeCost n P A s z w V T (resample z'.1 z'.2)) (J*(logSize n p^3/n)):=by
      refine ⟨z'.meas,z'.nn,z'.int,z'.est.trans ?_⟩
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add
        ((le_abs_self H).trans (le_add_of_nonneg_left zero_le_one)) le_rfl) rn
    obtain ⟨W,cw,dom,bad⟩:=charge_join dp jp rn (reg n p P data dim sδ) y
    have z₁:=cw.mul (by norm_num:(0:ℝ)≤2)
    refine ⟨_,⟨z₁.meas,z₁.nn,z₁.int,z₁.est.trans ?_⟩,?_⟩
    · rw [←mul_assoc,←mul_assoc,show (2:ℝ)*2=4 by norm_num]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) rn
    intro x w t q tu qu
    by_cases b:signedGood P M κ B a (1/2) R₀ Q₀ R Q x w
    · obtain ⟨u₀,c₀,u₁,c₁⟩:=b
      have h₀:=orig n p P A data fac st m s sn sy x u₀ c₀ t tu
      have h₁:=refit n p P A (weaken_data data kp mn) fac sq m s sn sy
        (resample x w) u₁ c₁ q qu
      exact ((add_le_add h₀ h₁).trans (dom (x,w))).trans
        (le_mul_of_one_le_left (cw.nn _) (by norm_num))
    have e:=bad (x,w) b
    exact (add_le_add (projected_unit P A ν _ _) (projected_unit P A ν _ _)).trans
      (by linarith only [e])
  · have v:2≤(4*(D+J)+2/ε^2)*(logSize n p^3/n):=by
      rw [←rate_squared]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (show 0≤4*(D+J) by positivity)) (sq_nonneg _))
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity:0<ε^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ εp.le (le_of_not_ge sm) 2)
        (by norm_num)
    refine ⟨fun _=>2,⟨measurable_const,fun _=>by norm_num,integrable_const _,by simpa using v⟩,?_⟩
    intro x w t q tu qu
    exact (add_le_add (projected_unit P A ν _ _) (projected_unit P A ν _ _)).trans (by norm_num)

end OrdinaryWildThreeHalves.EvenFit.One
