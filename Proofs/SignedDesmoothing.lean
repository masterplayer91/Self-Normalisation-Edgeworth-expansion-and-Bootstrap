import PairedOrthantRate
open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped BigOperators Topology ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion FixedDimension
open ProjectedSandwich (event)
-- A signed reference may have L² norm growing as fast as order n.
theorem signed_orthant_from_integral {k}(P G:Measure (V k))[IsProbabilityMeasure P][IsProbabilityMeasure G]
    (gm:∀j,G.map (fun x=>x j)=gaussianReal 0 1)(t:V k)(tan:0≤∑j,t j)(s:Fin k→Bool)
    (g:V k→ℝ)(gmz:Measurable g)(g2:MemLp g 2 G)(im:Integrable (fun x=>exp (dot 1 x)) P)(ig:Integrable (fun x=>g x*exp (dot 1 x)) G)
    {n β C E:ℝ}(n1:1≤n)(kfit:2*(k:ℝ)≤n)(bb:n⁻¹≤β)(cp:0≤C)(ep:0≤E)(eng:sqrt (∫x,g x^2 ∂G)≤E*n)
    (paid:let σ:=n^(-10:ℝ);(sqrt (2*π)*σ)⁻¹^k*
      (∫z,‖transform P (fun _=>1) id 1 (σ⁻¹ • z)-transform G g id 1 (σ⁻¹ • z)‖ ∂freq k) ≤ C*β):
    |P.real (event s t)-∫x in event s t,g x ∂G|≤
      (exp ((k:ℝ)/2)*C*exp 1+(k:ℝ)+E*((k:ℝ)+sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹))))*β:=by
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
  have f:=fixed_desmooth P G gm g gmz g2 t s 0 dp sp (zero_le_one' ℝ) ih tan (mul_nonneg cp b0) kd im ig (by simpa [σ] using paid)
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul] at f
  let v:=(k:ℝ)*(4*(sqrt (2*π))⁻¹)
  have vp:0≤v:=by dsimp [v];positivity
  have tt:(k:ℝ)*σ^2/d^2≤(k:ℝ)*h^2:=by
    rw [sid,div_eq_mul_inv,show (k:ℝ)*(h^10)^2*((d^2)⁻¹)=(k:ℝ)*h^12 by dsimp [d];field_simp;ring]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact pow_le_pow_of_le_one hp.le h1 (by norm_num:2≤12)
  have st:sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹*d))≤sqrt v*h^2:=by
    rw [show (k:ℝ)*(4*(sqrt (2*π))⁻¹*d)=v*(h^2)^2 by dsimp [v,d];ring,sqrt_mul vp,sqrt_sq (sq_nonneg h)]

  have ee:exp (σ^2*k/2)≤exp ((k:ℝ)/2):=by
    have ss:σ≤1:=by rw [sid];exact pow_le_one₀ hp.le h1
    have ww:σ^2≤1:=pow_le_one₀ sp.le ss
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ww (Nat.cast_nonneg k)) (by norm_num:(0:ℝ)≤2))
  have e:=mul_le_mul_of_nonneg_right ee (show 0≤C*β by positivity)
  have e':=mul_le_mul_of_nonneg_right e (exp_pos 1).le
  have h2:h^2≤β:=(show h^2≤h by simpa only [pow_one] using pow_le_pow_of_le_one hp.le h1 (by norm_num:1≤2)).trans bb
  have tn:=tt.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k))
  have prod:=mul_le_mul eng (add_le_add st tt)
    (add_nonneg (sqrt_nonneg _) (by positivity)) (mul_nonneg ep np.le)
  have idn:n*h^2=h:=by dsimp [h];field_simp;ring
  have bnd:E*n*(sqrt v*h^2+k*h^2)≤E*(k+sqrt v)*β:=by
    rw [show E*n*(sqrt v*h^2+k*h^2)=E*(k+sqrt v)*(n*h^2) by ring,idn]
    exact mul_le_mul_of_nonneg_left bb (by positivity)
  apply f.trans
  have rec:=prod.trans bnd
  dsimp only [v] at *
  linarith only [e',tn,rec]
#print axioms signed_orthant_from_integral
end SelfNormalized.EmpiricalCube
