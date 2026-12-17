import FixedJetIdentity
namespace SelfNormalized.BetaCubic
open MeasureTheory ProbabilityTheory Real Filter Set Specification Experiments ScalarEdgeworth PositiveScalar
open BetaScalarCoefficient BetaPopulation IndependentExpansion GrowingGaussian RowCoefficient DeletedGaussianTail
open scoped Topology
noncomputable section
theorem first (x:ℝ):signedCoefficient (row 1) gaussianIdentity (upper x) 2 1 =
 -(2/7:ℝ)*(1+2*x^2)*density x/6:=by
 obtain ⟨st,sp,fac⟩:=geometry 1
 have I:upper x=univ.pi (fun _:Fin 1=>Ioi x):=by ext y;simp [upper,Set.mem_univ_pi,Fin.forall_fin_one]
 rw [firstCoefficient_eq _ _ (upper x) (by norm_num:(0:ℝ)<1) (by norm_num:(0:ℝ)<1)
     (by norm_num:(3:ℝ)≤4) (moment 1 (by norm_num)) st sp fac (measurableSet_lt measurable_const (measurable_pi_apply 0)),
   I,productFirstCorrection _ _ (fun _:Fin 1=>Beta23Law.scalar) rfl st fac _ (fun _=>measurableSet_Ioi)]
 have E:gMass (Ioi x) = fun u=>1-face x u 0:=by
   funext u
   have h:=gaussianIicShift x u
   change (gaussianReal u 1).real _=_
   rw [←h,←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one];rfl
 have s3:iteratedDeriv 3 (fun u=>face x u 0) 0=(1-x^2)*density x:=by
   simpa only [iteratedDeriv_succ,iteratedDeriv_zero,Function.iterate_succ_apply',Function.iterate_zero_apply] using shift_third x
 have s1:iteratedDeriv 1 (fun u=>face x u 0) 0= -density x:=by simpa using shift_derivative x 0
 have g(k:ℕ)(hp:0<k):gd (Ioi x) k 0= -iteratedDeriv k (fun u=>face x u 0) 0:=by
   unfold gd;rw [E,iteratedDeriv_const_sub hp]
   exact iteratedDeriv_neg _ _ _
 simp only [Fin.sum_univ_one,Beta23Law.skewness,g 3 (by decide),g 1 (by decide),s3,s1,otherMass]
 simp [Finset.univ_unique];ring
theorem leading : Tendsto (fun x:ℝ=> signedCoefficient (row 1) gaussianIdentity (upper x) 2 1 /
   (x^3*Q x)) atTop (𝓝 (-(2/21):ℝ)):=by
 have h:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
 have H:=((h.const_add 2).mul CriticalProducts.gaussian_mills).const_mul (-(2/7:ℝ)/6)
 norm_num at H
 apply H.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
 rw [first]
 have qp:0<Q x:=CriticalProducts.gaussian_survival_pos _
 change -(1/21*((2+(x^2)⁻¹)*(density x/x/Q x)))=_
 field_simp [xp.ne',qp.ne'];ring
end
end SelfNormalized.BetaCubic
#print axioms SelfNormalized.BetaCubic.leading
