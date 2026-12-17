import SignedPrimitiveOrthants
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Cramer Specification Experiments FixedDimension RowCoefficient
open ProjectedSandwich (event factorLaw)
def nativeParent {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→V k)(xm:Measurable X):RowLaw k:=
  ⟨μ.map X,isProbabilityMeasure_map xm.aemeasurable⟩

/-- All matching, third moments and a scaled third absolute moment come from
the same bounded standardized physical row, including for empirical measures. -/
theorem native_third_inputs {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:Ω→V k)(xm:Measurable X)(r:Ω→ℝ)(A:Matrix (Fin k) (Fin k) ℝ){B:ℝ}(Bp:0≤B)
    (n:ℕ)(hn:0<n)(bd:∀x,0≤r x ∧ (sqrt (n:ℝ))⁻¹*r x≤B)(xb:∀x,‖X x‖≤r x)
    (xc:∀j,∫x,X x j ∂μ=0)(cov:∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)
    (diag:∀i,(A*A.transpose) i i=1):
    let P:=nativeParent μ X xm
    (∀j,Integrable (fun x=>X x j) μ) ∧ (∀i j,Integrable (fun x=>X x i*X x j) μ) ∧
    (∀i j l,Integrable (fun x=>X x i*X x j*X x l) μ) ∧
    (∀i j l,(∫x,X x i*X x j*X x l ∂μ)=third P i j l) ∧
    momentBound P 3 (B*sqrt n) ∧ standardRows P ∧ A*A.transpose=correl P:=by
  intro P
  have np:0<(n:ℝ):=by exact_mod_cast hn
  let S:=B*sqrt n
  have sp:0≤S:=by dsimp [S];positivity
  have xbd(x:Ω)(j:Fin k):|X x j|≤S:=by
    have v: r x≤B*sqrt n:=by
      have q: r x/sqrt n≤B:=by simpa [div_eq_inv_mul] using (bd x).2
      exact (div_le_iff₀ (sqrt_pos.mpr np)).mp q
    exact (show |X x j|≤‖X x‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (X x) j).trans ((xb x).trans v)
  have mc(j:Fin k):Measurable (fun x=>X x j):=(measurable_pi_apply j).comp xm
  have i1(j:Fin k):Integrable (fun x=>X x j) μ:=(integrable_const (μ:=μ) S).mono' (mc j).aestronglyMeasurable (ae_of_all _ fun x=>xbd x j)
  have i2(i j:Fin k):Integrable (fun x=>X x i*X x j) μ:=by
    apply (integrable_const (μ:=μ) (S*S)).mono' ((mc i).mul (mc j)).aestronglyMeasurable
    filter_upwards with x;simp only [Real.norm_eq_abs,abs_mul];exact mul_le_mul (xbd x i) (xbd x j) (abs_nonneg _) sp
  have i3(i j l:Fin k):Integrable (fun x=>X x i*X x j*X x l) μ:=by
    apply (integrable_const (μ:=μ) ((S*S)*S)).mono' (((mc i).mul (mc j)).mul (mc l)).aestronglyMeasurable
    filter_upwards with x;simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (mul_le_mul (xbd x i) (xbd x j) (abs_nonneg _) sp) (xbd x l) (abs_nonneg _) (mul_nonneg sp sp)
  have eq:A*A.transpose=correl P:=by
    ext i j;dsimp [correl,P,nativeParent];rw [integral_map xm.aemeasurable (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable)];exact (cov i j).symm
  refine ⟨i1,i2,i3,?_,?_,?_,eq⟩
  · intro i j l;dsimp [third,P,nativeParent];rw [integral_map xm.aemeasurable ((((measurable_pi_apply i).mul (measurable_pi_apply j)).mul (measurable_pi_apply l)).aestronglyMeasurable)]
  · intro j
    have z(x:Ω): |X x j|^3≤S*(X x j*X x j):=by
      have q:=mul_le_mul_of_nonneg_right (xbd x j) (sq_nonneg (X x j))
      calc _=|X x j| * (X x j)^2:=by rw [←sq_abs (X x j)];ring
           _≤_:=q.trans_eq (by ring)
    have h3:Integrable (fun x=>|X x j|^3) μ:=( (i2 j j).const_mul S).mono' ((mc j).abs.pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg (X x j)) 3)];exact z x)
    have tm:Measurable (fun y:V k=>|y j|^3):=(measurable_pi_apply j).abs.pow_const 3
    simp only [show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast]
    change Integrable _ (μ.map X) ∧ (∫y,|y j|^3 ∂μ.map X)≤_
    rw [integrable_map_measure tm.aestronglyMeasurable xm.aemeasurable,integral_map xm.aemeasurable tm.aestronglyMeasurable]
    refine ⟨h3,?_⟩
    have v:=integral_mono h3 ((i2 j j).const_mul S) z
    rw [integral_const_mul,cov j j,diag j,mul_one] at v;exact v
  · intro j;constructor
    · dsimp [P,nativeParent];rw [integral_map xm.aemeasurable (measurable_pi_apply j).aestronglyMeasurable];exact xc j
    · rw [←eq];exact diag j

/-- Single physical parent form, allowing an empirical row law, arbitrary
mixed skewness, arbitrary bounded central corners and varying fourth moments. -/
theorem signed_native_orthants (k:ℕ)(hk:0<k)(T:ℝ){B M b ρ κ K:ℝ}
    (Bp:0≤B)(mp:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V k)(xm:Measurable X)(r:Ω→ℝ)(A:Matrix (Fin k) (Fin k) ℝ){β:ℝ},
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=(n:ℝ)^(11+5*(k:ℝ))
    Measurable r→(n:ℝ)⁻¹≤β→
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    (∀j,∫x,X x j ∂μ=0)→(∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)→
    (∀i,(A*A.transpose) i i=1)→
    (∀v:V k,κ*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
      GaussianOrthant.bil (A*A.transpose) v v≤K*rowEnergy v)→
    (∀t:V k,b≤‖t‖→‖t‖≤L→‖phi μ (linLoad X t)‖≤ρ)→
    ∀(s:Fin k→Bool)(t:V k),-T≤∑j,t j→
    |(transformedLaw (n:=n) μ X).real (event s t)-
      (∫x in event s t,frozenReference (nativeParent μ X xm) A n 0 x ∂factorLaw A)|≤C*β:=by
  obtain ⟨C,cp,base⟩:=bounded_signed_fixed_orthants k hk T Bp mp Bp bp r0 r1 κp Kp
  refine ⟨C,cp,?_⟩;filter_upwards [base,eventually_ge_atTop (1:ℕ)] with n run hp
  intro Ω _ μ _ X xm r A β h L rm bb bd xb m2 m4 xc cov diag spec ann
  have n0:0<n:=by omega
  obtain ⟨ix,xi,ti,tc,mom,std,fac⟩:=native_third_inputs μ X xm r A Bp n n0 bd xb xc cov diag
  have sp:spectralBounds (nativeParent μ X xm) κ K:=fun v=>by simpa [←fac,GaussianOrthant.bil,rowEnergy,mul_assoc] using spec v
  exact run μ X r (nativeParent μ X xm) A xm rm bb bd xb m2 m4 ix xc xi cov ti tc
     (by positivity) le_rfl mom std sp (fun i j=>congrFun (congrFun fac i) j) ann
#print axioms signed_native_orthants
end SelfNormalized.EmpiricalCube
