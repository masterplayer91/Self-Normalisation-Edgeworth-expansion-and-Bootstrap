import ActualOrthantTransforms
open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped BigOperators Topology ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion FixedDimension
open ProjectedSandwich (event)

/-- The branch where the odd cumulant can be exponentiated and the
complementary Gaussian-damped branch meet at β(1+‖ξ‖₂)⁶ of order one.
This remains uniform for discrete parents with fourth moment varying with n. -/
theorem two_band_integration (k:ℕ) {c K A B D:ℝ}(cp:0<c)(Kp:0<K)(ap:0≤A)(bp:0≤B)(dp:0≤D):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℝ in atTop,∀{β:ℝ},n⁻¹≤β→
    ∀(F R:V k→ℂ),Measurable F→Measurable R→(∀x,‖F x‖≤A)→
    (∀ξ,let u:=∑j,(ξ j)^2;let y:=1+sqrt u;
      K*β*y^6≤1→‖F ξ-R ξ‖≤D*β*y^6*exp (-c*u))→
    (∀ξ,(∀j,|ξ j|≤n^(11+5*(k:ℝ)))→‖F ξ‖≤A*exp (-c*min (∑j,(ξ j)^2) n)) →
    (∀ξ,‖R ξ‖≤B*exp (-c*(∑j,(ξ j)^2))) →
    let σ:=n^(-10:ℝ)
    (sqrt (2*π)*σ)⁻¹^k*(∫z,‖F (σ⁻¹ • z)-R (σ⁻¹ • z)‖ ∂freq k) ≤ C*β:=by
  let U:=D+(A+B)*K
  have up:0≤U:=by dsimp [U];positivity
  obtain ⟨C,cc,fn⟩:=finite_band_integration k cp cp
  refine ⟨1+C*(U+A+B),by positivity,?_⟩
  filter_upwards [fn,eventually_ge_atTop (1:ℝ)] with n nbase n1
  intro β bb F R mf mr fb low far ref σ
  have np:0<n:=by linarith
  have βp:0≤β:=(inv_pos.mpr np).le.trans bb
  have bd(ξ:V k)(h:1+sqrt (∑j,(ξ j)^2)≤n^(1/64:ℝ)):
      ‖F ξ-R ξ‖≤U*β*(1+sqrt (∑j,(ξ j)^2))^8*exp (-c*(∑j,(ξ j)^2)):=by
    let E:=∑j,(ξ j)^2;let y:=1+sqrt E
    have e0:0≤E:=sum_nonneg (fun j _=>sq_nonneg (ξ j))
    have y1:1≤y:=by dsimp [y];linarith only [sqrt_nonneg E]
    have y0:0≤y:=zero_le_one.trans y1
    have yu:y^6≤y^8:=pow_le_pow_right₀ y1 (by norm_num)
    have e1:E≤n:=by
      have b:sqrt E≤n^(1/64:ℝ):=by linarith only [h]
      have v:=pow_le_pow_left₀ (sqrt_nonneg E) b 2
      rw [sq_sqrt e0,←rpow_mul_natCast np.le] at v
      simpa only [rpow_one] using v.trans (rpow_le_rpow_of_exponent_le n1 (by norm_num :(1/64:ℝ)*(2:ℕ)≤1))
    have jn:∀j,|ξ j|≤n^(11+5*(k:ℝ)):=by
      intro j
      have v:|ξ j|≤sqrt E:=le_sqrt_of_sq_le (by rw [sq_abs];exact single_le_sum (fun l _=>sq_nonneg (ξ l)) (mem_univ j))
      have b:sqrt E≤n^(1/64:ℝ):=by linarith only [h]
      exact (v.trans b).trans (rpow_le_rpow_of_exponent_le n1 (by linarith only [Nat.cast_nonneg (α:=ℝ) k]))
    change ‖F ξ-R ξ‖≤U*β*y^8*exp (-c*E)
    by_cases small:K*β*y^6≤1
    · have d:D≤U:=by dsimp [U];linarith only [mul_nonneg (add_nonneg ap bp) Kp.le]
      exact (low ξ small).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right d βp) yu (by positivity) (by positivity)) (exp_pos _).le)
    · have ss:1≤K*β*y^6:=(lt_of_not_ge small).le
      have hfar:=far ξ jn;change ‖F ξ‖≤A*exp (-c*min E n) at hfar;rw [min_eq_left e1] at hfar
      have v:=add_le_add hfar (ref ξ)
      have huge:A+B≤U*β*y^8:=by
        have u:(A+B)*K≤U:=by unfold U;linarith
        calc _ ≤ (A+B)*(K*β*y^6):=(le_mul_of_one_le_right (add_nonneg ap bp) ss)
             _ = ((A+B)*K)*β*y^6:=by ring
             _ ≤_:=mul_le_mul (mul_le_mul_of_nonneg_right u βp) yu (by positivity) (by positivity)
      apply (norm_sub_le ..).trans;apply v.trans
      change A*exp (-c*E)+B*exp (-c*E)≤_
      rw [←add_mul];exact mul_le_mul_of_nonneg_right huge (exp_pos _).le
  have base:=nbase bb ap bp up F R mf mr fb bd far (fun ξ=>by
    apply (ref ξ).trans;apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact le_mul_of_one_le_right bp (one_le_pow₀ (by linarith only [sqrt_nonneg (∑j,(ξ j)^2)])))
  exact base.trans (mul_le_mul_of_nonneg_right (by linarith) βp)

/-- Converting the paid Fourier integral into the actual mixed open/closed
orthant probability. Fourth-moment β also dominates the true deconvolution
cost for every fixed k and every nonnegative orthant corner. -/
theorem ordinary_orthant_from_integral {k}(P G:Measure (V k))[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (gm:∀j,G.map (fun x=>x j)=gaussianReal 0 1)(t:V k)(tan:0≤∑j,t j)(s:Fin k→Bool)
    (im:Integrable (fun x=>exp (dot 1 x)) P)(ig:Integrable (fun x=>exp (dot 1 x)) G)
    {n β C:ℝ}(n1:1≤n)(kfit:2*(k:ℝ)≤n)(bb:n⁻¹≤β)(cp:0≤C)
    (paid:let σ:=n^(-10:ℝ);(sqrt (2*π)*σ)⁻¹^k*
      (∫z,‖transform P (fun _=>1) id 1 (σ⁻¹ • z)-transform G (fun _=>1) id 1 (σ⁻¹ • z)‖ ∂freq k) ≤ C*β):
    |P.real (event s t)-G.real (event s t)|≤
      (exp ((k:ℝ)/2)*C*exp 1+2*(k:ℝ)+sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹)))*β:=by
  let h:=n⁻¹;let d:=h^4;let σ:=n^(-10:ℝ)
  have np:0<n:=by linarith
  have hp:0<h:=inv_pos.mpr np
  have h1:h≤1:=inv_le_one_of_one_le₀ n1
  have b0:0≤β:=hp.le.trans bb
  have dp:0<d:=pow_pos hp _
  have sp:0<σ:=rpow_pos_of_pos np _
  have sid:σ=h^10:=by dsimp only [σ,h];rw [←rpow_natCast,←rpow_neg_one,←rpow_mul np.le];norm_num
  have h4:d≤h:=by dsimp only [d];simpa only [pow_one] using pow_le_pow_of_le_one hp.le h1 (by norm_num:1≤4)
  have kd:(k:ℝ)*d≤1/2:=by
    have u:(k:ℝ)*h≤1/2:=by dsimp only [h];rw [←div_eq_mul_inv];apply (div_le_iff₀ np).mpr;linarith
    exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k)).trans u
  have ih:1≤1+∑j,t j:=by linarith
  have f:=fixed_desmooth P G gm (fun _=>1) measurable_const (memLp_const _) t s 0 dp sp (zero_le_one' ℝ) ih tan (mul_nonneg cp b0) kd im (by simpa using ig) (by simpa [σ] using paid)
  have gp:(∫x in event s t,(1:ℝ) ∂G)=G.real (event s t):=by simp
  simp only [gp,one_pow,integral_const,measureReal_univ_eq_one,one_smul,sqrt_one,one_mul,pow_zero,
    Nat.factorial_zero,Nat.cast_one] at f
  let v:=(k:ℝ)*(4*(sqrt (2*π))⁻¹)
  have vp:0≤v:=by dsimp [v];positivity
  have tt:(k:ℝ)*σ^2/d^2≤(k:ℝ)*β:=by
    rw [sid,div_eq_mul_inv,show (k:ℝ)*(h^10)^2*((d^2)⁻¹)=(k:ℝ)*h^12 by dsimp [d];field_simp;ring]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (show h^12≤h by simpa only [pow_one] using pow_le_pow_of_le_one hp.le h1 (by norm_num:1≤12)).trans bb
  have st:sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹*d))≤sqrt v*β:=by
    rw [show (k:ℝ)*(4*(sqrt (2*π))⁻¹*d)=v*(h^2)^2 by dsimp [v,d];ring,sqrt_mul vp,sqrt_sq (sq_nonneg h)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact (show h^2≤h by simpa only [pow_one] using pow_le_pow_of_le_one hp.le h1 (by norm_num:1≤2)).trans bb
  have ee:exp (σ^2*k/2)≤exp ((k:ℝ)/2):=by
    have ss:σ≤1:=by rw [sid];exact pow_le_one₀ hp.le h1
    have ww:σ^2≤1:=pow_le_one₀ sp.le ss
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ww (Nat.cast_nonneg k)) (by norm_num:(0:ℝ)≤2))
  have e:=mul_le_mul_of_nonneg_right ee (show 0≤C*β by positivity)
  have e':=mul_le_mul_of_nonneg_right e (exp_pos 1).le
  apply f.trans;dsimp only [v] at *;linarith only [tt,st,e']

#print axioms two_band_integration
#print axioms ordinary_orthant_from_integral
end SelfNormalized.EmpiricalCube
