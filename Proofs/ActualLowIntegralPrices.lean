import RetainedPairIntegrals
import LowRetainedPrices
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open BootstrapInterpolation
variable {Ω E:Type*}[MeasurableSpace Ω][NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
set_option maxHeartbeats 500000

theorem actual_first_integral_price (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)(iJ:∀a,Integrable (m.J a) μ)
    (n:ℕ)[NeZero n]{h H B:ℝ}(hp:0≤h)(scale:(n:ℝ)*h^2=1)(hp':0≤H)(bp:0≤B)(W:Ω→ℝ)(wp:∀x,0≤W x)
    (wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ){f:E→ℝ}(sf:jetBound 3 B f)(o:E)(L:Bool→Ω→ℝ)
    (iL:∀b,Integrable (L b) μ)(point:∀b x,|m.R b x f o-h^4*L b x|≤H*(h*W x)^6):
    (n:ℝ)*|retainedIntegral μ m 1 f o-h^4*(∫x,L true x-L false x ∂μ)|≤2*H*(∫x,W x^6 ∂μ)/(n:ℝ)^2:=by
  have I(b):=single_residual_integrable μ m me iJ b bp sf o
  have D(x):|m.diffR x f o-h^4*(L true x-L false x)|≤(2*H*h^6)*W x^6:=by
    rw [show m.diffR x f o-h^4*(L true x-L false x)=
        (m.R true x f o-h^4*L true x)-(m.R false x f o-h^4*L false x) by unfold Marks.diffR;ring]
    exact (abs_sub _ _).trans ((add_le_add (point true x) (point false x)).trans_eq (by ring))
  have eq:retainedIntegral μ m 1 f o-h^4*(∫x,L true x-L false x ∂μ)=
    ∫x,m.diffR x f o-h^4*(L true x-L false x) ∂μ:=by
    have t:=integral_sub ((I true).sub (I false)) (((iL true).sub (iL false)).const_mul (h^4))
    simp only [Pi.sub_apply,integral_const_mul] at t
    exact t.symm
  have d:=norm_integral_le_of_norm_le (f:=fun x=>m.diffR x f o-h^4*(L true x-L false x)) ((wi 6 le_rfl).const_mul (2*H*h^6)) (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using D x))
  rw [Real.norm_eq_abs,integral_const_mul] at d
  have pn:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  have dn:(n:ℝ)*h^6=1/(n:ℝ)^2:=by field_simp;linear_combination (n*n*h^4+n*h^2+1)*scale
  rw [eq];apply (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)).trans
  rw [show (n:ℝ)*((2*H*h^6)*(∫x,W x^6 ∂μ))=2*H*(∫x,W x^6 ∂μ)*((n:ℝ)*h^6) by ring,dn];apply le_of_eq;ring

theorem actual_second_integral_price (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)(iJ:∀a,Integrable (m.J a) μ)
    (n:ℕ)[NeZero n]{h H B:ℝ}(hp:0≤h)(scale:(n:ℝ)*h^2=1)(hp':0≤H)(bp:0≤B)(W:Ω→ℝ)(wp:∀x,0≤W x)
    (wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ){f:E→ℝ}(sf:jetBound 6 B f)(o:E)(L:Bool→Bool→Ω→Ω→ℝ)
    (iL:∀a b,Integrable (fun w:Ω×Ω=>L a b w.1 w.2) (μ.prod μ))
    (point:∀a b x y,|m.R a x (m.R b y f) o-h^6*L a b x y|≤H*((h*W x)^5*(h*W y)^3+(h*W x)^4*(h*W y)^4+(h*W x)^3*(h*W y)^5)):
    (n.choose 2:ℝ)*|retainedIntegral μ m 2 f o-h^6*(∫w:Ω×Ω,fourDiff L w.1 w.2 ∂μ.prod μ)|
    ≤12*H*(∫x,W x^2 ∂μ)*(∫x,W x^6 ∂μ)/(n:ℝ)^2:=by
  let R:=fun a b x y=>m.R a x (m.R b y f) o
  let G:=fun w:Ω×Ω=>W w.1^5*W w.2^3+W w.1^4*W w.2^4+W w.1^3*W w.2^5
  let D:=fun (Z:Bool→Bool→Ω→Ω→ℝ) (w:Ω×Ω)=>fourDiff Z w.1 w.2
  have I(a b):=pair_residual_integrable μ m me iJ a b bp sf o
  have IntZ (Z:Bool→Bool→Ω→Ω→ℝ)(iz:∀a b,Integrable (fun w:Ω×Ω=>Z a b w.1 w.2) (μ.prod μ)):Integrable (D Z) (μ.prod μ):=
    (((iz true true).sub (iz false true)).sub (iz true false)).add (iz false false)
  have iq:retainedIntegral μ m 2 f o-h^6*(∫w,D L w ∂μ.prod μ)=∫w,D R w-h^6*D L w ∂μ.prod μ:=by
    rw [integral_sub (IntZ R I) ((IntZ L iL).const_mul (h^6)),integral_const_mul];exact congrArg (·-_) (retained_pair_integral μ m me iJ bp sf o)
  have bd(w:Ω×Ω):|D R w-h^6*D L w|≤(4*H*h^8)*G w:=by
    let e:=fun a b=>R a b w.1 w.2-h^6*L a b w.1 w.2
    have B(a b):|e a b|≤H*h^8*G w:=(point a b w.1 w.2).trans_eq (by unfold G;ring)
    have aa:D R w-h^6*D L w=(e true true-e false true)-(e true false-e false false):=by unfold D fourDiff e;ring
    have duo(b):|e true b-e false b|≤2*(H*h^8*G w):=(abs_sub _ _).trans (by linarith only [B true b,B false b])
    rw [aa];apply (abs_sub _ _).trans;exact (add_le_add (duo true) (duo false)).trans_eq (by ring)
  let M:=fun k:ℕ=>∫x,W x^k ∂μ
  have im(i j:ℕ)(l:i≤6)(r:j≤6):Integrable (fun w:Ω×Ω=>W w.1^i*W w.2^j) (μ.prod μ):=(wi i l).mul_prod (wi j r)
  have ig:Integrable G (μ.prod μ):=((im 5 3 (by decide) (by decide)).add (im 4 4 (by decide) (by decide))).add (im 3 5 (by decide) (by decide))
  have vG:(∫w,G w ∂μ.prod μ)=M 3*M 5+M 4^2+M 5*M 3:=by
    have a:=integral_add ((im 5 3 (by decide) (by decide)).add (im 4 4 (by decide) (by decide))) (im 3 5 (by decide) (by decide))
    have b:=integral_add (im 5 3 (by decide) (by decide)) (im 4 4 (by decide) (by decide))
    simp only [Pi.add_apply] at a
    unfold G;rw [a,b,integral_prod_mul (fun x=>W x^5) (fun x=>W x^3),integral_prod_mul (fun x=>W x^4) (fun x=>W x^4),integral_prod_mul (fun x=>W x^3) (fun x=>W x^5)];dsimp [M];ring
  have nr:=norm_integral_le_of_norm_le (f:=fun w=>D R w-h^6*D L w) (ig.const_mul (4*H*h^8)) (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using bd w))
  rw [Real.norm_eq_abs,integral_const_mul,vG] at nr
  have p(i):0≤M i:=integral_nonneg fun x=>pow_nonneg (wp x) i
  have ir:=retained_interpolation μ W wp wi
  have q:=(retained_sixth_budget (n:=n) hp scale (p 2) (p 3) (p 4) (p 5) (p 6) ir.1 ir.2.1 ir.2.2).2.1
  rw [iq];apply (mul_le_mul_of_nonneg_left nr (Nat.cast_nonneg _)).trans
  have fin:=mul_le_mul_of_nonneg_left q (show 0≤4*H by positivity)
  convert fin using 1 <;> dsimp only [M] <;> ring
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.actual_first_integral_price
#print axioms SelfNormalized.EmpiricalCalibration.actual_second_integral_price
