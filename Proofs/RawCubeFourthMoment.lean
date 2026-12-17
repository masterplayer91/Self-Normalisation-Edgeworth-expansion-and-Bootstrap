import RawCubeFiniteWindow
import RawCubeMomentBudget
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments ShiftedInversion EmpiricalFrequency
open PolynomialBandShift (Frame features)

set_option maxHeartbeats 1000000 in
/-- Actual raw max-absolute componentwise self-normalized CDF, all n≥1.
The constant is uniform over all fourth moments, finite discrete parents,
and trial radii in [0,T]. The sole frequency window has polynomial upper
endpoint for fixed p. Upper support is needed only almost everywhere. -/
theorem raw_cube_fourth_moment (p:ℕ)[NeZero p]{B b ρ κ K T:ℝ}
    (Bp:0≤B)(tp:0≤T)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ),0<n→∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(A:Matrix (Fin p) (Fin p) ℝ){q:ℕ}(F:Frame p q 2),
    Measurable X→(∀ᵐ x ∂μ,(sqrt (n:ℝ))⁻¹*‖X x‖≤B)→
    (∀i,∫x,X x i ∂μ=0)→(∀i j,∫x,X x i*X x j ∂μ=(A*A.transpose) i j)→
    (∀i,(A*A.transpose) i i=1)→
    (∀w:V p,κ*rowEnergy w≤GaussianOrthant.bil (A*A.transpose) w w ∧ GaussianOrthant.bil (A*A.transpose) w w≤K*rowEnergy w)→
    (∀t∈PolynomialBandShift.band b (2*maxFreq n p),
      ‖∫x,liftedPhase (fun i y=>features F i (X y)) t x ∂μ‖≤ρ)→∀t∈Icc 0 T,
    |(Measure.pi (fun _:Fin n=>μ)).real {x|maximum .absolute (fun i=>X (x i))≤t}-EmpiricalGaussian.diagonalCdf A true t|≤
      C*(1+∫x,‖X x‖^4 ∂μ)/(n:ℝ):=by
  obtain ⟨D,dp,raw⟩:=finite_window_raw_cube p (B:=1+B) (M:=2+2*(p:ℝ)) (U:=1) (by positivity) (by positivity) (by norm_num) tp bp r0 r1 (K:=K) κp
  obtain ⟨N,Nbd⟩:=eventually_atTop.1 raw
  let C:=1+N+8*D
  have Cpos:0<C:=by dsimp [C];positivity
  refine ⟨C,Cpos,?_⟩
  intro n hn Ω _ μ _ X A q F xm supp xc xg diag sp gap t tI
  let h:=(sqrt (n:ℝ))⁻¹
  let E:={x|h*‖X x‖≤B}
  let Y:=E.indicator X
  have me:MeasurableSet E:=measurableSet_le (measurable_const.mul xm.norm) measurable_const
  have ym:Measurable Y:=xm.indicator me
  have eq:Y=ᵐ[μ]X:=by filter_upwards [supp] with x hx;exact (Set.indicator_of_mem (s:=E) hx X)
  have yb(x):h*‖Y x‖≤B:=by by_cases hx:x∈E;change h*‖E.indicator X x‖≤B;rw [Set.indicator_of_mem hx];exact hx;simpa [Y,hx] using Bp
  have ex(j):∫x,Y x j ∂μ=0:=(integral_congr_ae (eq.mono fun x he=>congrFun he j)).trans (xc j)
  have cv(i j):∫x,Y x i*Y x j ∂μ=(A*A.transpose) i j:=(integral_congr_ae (eq.mono (fun x he=>by simp only [he]))).trans (xg i j)
  have gp(z)(hz:z∈PolynomialBandShift.band b (2*maxFreq n p)):
      ‖∫x,liftedPhase (fun i y=>features F i (Y y)) z x ∂μ‖≤ρ:=by
    have e:=integral_congr_ae (eq.mono fun x he=>show liftedPhase (fun i y=>features F i (Y y)) z x=liftedPhase (fun i y=>features F i (X y)) z x by simp [liftedPhase,he])
    rw [e];exact gap z hz
  have ik:(∫x,‖Y x‖^4 ∂μ)=∫x,‖X x‖^4 ∂μ:=integral_congr_ae (eq.mono (fun x he=>congrArg (fun z:V p=>‖z‖^4) he))
  let aY:=fun x:Fin n→Ω=>maximum .absolute (fun i=>Y (x i))
  let aX:=fun x:Fin n→Ω=>maximum .absolute (fun i=>X (x i))
  let P:=Measure.pi (fun _:Fin n=>μ)
  have eql:∀ᵐ x ∂P,∀i,Y (x i)=X (x i):=Filter.eventually_all.2 (fun i=> (Measure.tendsto_eval_ae_ae (μ:=fun _:Fin n=>μ) (i:=i)).eventually eq)
  have eqm:P.real {x|aY x≤t}=P.real {x|aX x≤t}:=measureReal_congr (eql.mono (fun x hx=>show (aY x≤t)=(aX x≤t) by simp [aY,aX,hx]))
  let m:=1+∫x,‖X x‖^4 ∂μ
  have m1:1≤m:=le_add_of_nonneg_right (integral_nonneg fun _=>by positivity)
  have np:0<(n:ℝ):=by exact_mod_cast hn
  change |P.real {x|aX x≤t}-_|≤C*m/(n:ℝ)
  by_cases nbig:N≤n
  · have model:=quartic_trial_model hn μ Y A F ym yb ex cv diag sp gp
    have e:=Nbd n nbig μ Y (fun x=>1+‖Y x‖) A F model t tI
    change |P.real {x|aY x≤t}-_|≤D*((8*(1+∫x,‖Y x‖^4 ∂μ))/(n:ℝ)) at e
    rw [eqm,ik] at e
    apply e.trans;change D*(8*m/(n:ℝ))≤C*m/(n:ℝ)
    rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ np.le
    have cd:8*D≤C:=by dsimp [C];linarith [(Nat.cast_nonneg N:0≤(N:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right cd (zero_le_one.trans m1)]
  · have nn:(n:ℝ)≤N:=by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge nbig))
    have cheap: |P.real {x|aX x≤t}-EmpiricalGaussian.diagonalCdf A true t|≤1:=by
      exact abs_le.mpr ⟨by linarith only [measureReal_nonneg (μ:=P) (s:={x|aX x≤t}),show EmpiricalGaussian.diagonalCdf A true t≤1 from measureReal_le_one],
        by linarith only [show 0≤EmpiricalGaussian.diagonalCdf A true t from measureReal_nonneg,measureReal_le_one (μ:=P) (s:={x|aX x≤t})]⟩
    apply cheap.trans;apply (le_div_iff₀ np).2
    have c:C≥(N:ℝ):=by dsimp [C];linarith only [dp]
    linarith only [mul_le_mul_of_nonneg_left m1 Cpos.le,c,nn]
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.raw_cube_fourth_moment
