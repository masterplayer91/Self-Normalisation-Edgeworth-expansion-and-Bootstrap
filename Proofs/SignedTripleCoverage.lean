import ActualThreeRows
open MeasureTheory Real Set Finset Function
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open BootstrapInterpolation
variable {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 800000

/-- The actual three signed row replacements, with binomial weight.
No unsigned third-moment estimate is substituted for the mixed origin jet.
The constant is chosen before the row law and sample size. -/
theorem retained_third_price :
    ∃K:ℝ,0<K ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(n:ℕ)[NeZero n]
    (h H:ℝ),0≤h→(n:ℝ)*h^2=1→0≤H→∀(W:Ω→ℝ), (∀x,0≤W x)→(∀j:ℕ,j≤6→Integrable (fun x=>W x^j) μ)→
    ∀(v:Bool→Ω→RowShape E),(∀a x,‖v a x‖≤1)→
    (∀a x,m.u a x=(h*W x) • (v a x 0) ∧ m.s a x=(h*W x)^2 • (v a x 1) ∧
      m.k a x=(h*W x)^3 • (v a x 2)+(h*W x)^4 • (v a x 3))→
    ∀(f:E→ℝ),ContDiff ℝ 10 f→(∀i≤10,∀z,‖iteratedFDeriv ℝ i f z‖≤H)→∀o:E,
    (∀a b c x y z,physicalJet (threeAmplitudeLift (v c z) (v b y) (v a x) (h*W z) (h*W y) (h*W x) f)
       (origin₃ o) (ax₃₁ (h*W z)) (ax₃₂ (h*W y)) (ax₃₃ (h*W x)) 3 3 3 0 0 0=0)→
       (n.choose 3:ℝ)*|retainedIntegral μ m 3 f o|≤K*H*(∫x,W x^2 ∂μ)^2*(∫x,W x^6 ∂μ)/(n:ℝ)^2:=by
  obtain ⟨L,l1,price⟩:=three_curve_price (E:=E)
  refine ⟨24*L,by linarith,?_⟩
  intro μ _ m n _ h H hp sc Hp W wp wi v sv mv f sf B o parity
  let ν:=μ.prod (μ.prod μ)
  let M:=fun j:ℕ=>∫x,W x^j ∂μ
  have pos(i):0≤M i:=integral_nonneg fun w=>pow_nonneg (wp w) _
  let mon:=fun (i j k:ℕ)(w:ThreeRows Ω)=>W w.1^i*(W w.2.1^j*W w.2.2^k)
  have im(i j k:ℕ)(l:i≤6)(r:j≤6)(s:k≤6):Integrable (mon i j k) ν:=
    (wi i l).mul_prod ((wi j r).mul_prod (wi k s))
  have val(i j k:ℕ):(∫w,mon i j k w ∂ν)=M i*(M j*M k):=by
    dsimp only [mon,ν,M];rw [integral_prod_mul (fun x=>W x^i) (fun w:Ω×Ω=>W w.1^j*W w.2^k),integral_prod_mul (fun x=>W x^j) (fun x=>W x^k)]
  let G:=fun w=>mon 4 3 3 w+mon 3 4 3 w+mon 3 3 4 w
  have iG:Integrable G ν:=((im 4 3 3 (by decide) (by decide) (by decide)).add
      (im 3 4 3 (by decide) (by decide) (by decide))).add (im 3 3 4 (by decide) (by decide) (by decide))
  have vG:(∫w,G w ∂ν)=3*M 3^2*M 4:=by
    have e₁:=integral_add ((im 4 3 3 (by decide) (by decide) (by decide)).add
      (im 3 4 3 (by decide) (by decide) (by decide))) (im 3 3 4 (by decide) (by decide) (by decide))
    have e₂:=integral_add (im 4 3 3 (by decide) (by decide) (by decide)) (im 3 4 3 (by decide) (by decide) (by decide))
    simp only [Pi.add_apply] at e₁
    change (∫w,mon 4 3 3 w+mon 3 4 3 w+mon 3 3 4 w ∂ν)=_
    rw [e₁,e₂,val,val,val];ring

  have ep(a x)(g:E→ℝ):m.R a x g=curveRem (v a x) (h*W x) g:=by
    rw [Marks.R,(mv a x).1,(mv a x).2.1,(mv a x).2.2];rfl
  have per(a b c:Bool)(x y z:Ω):|m.R c z (m.R b y (m.R a x f)) o|≤ L*H*h^10*G (x,y,z):=by
    simp_rw [ep]
    have pr:=price Hp sf B (v c z) (v b y) (v a x) (h*W z) (h*W y) (h*W x) o (sv _ _) (sv _ _) (sv _ _)
      (mul_nonneg hp (wp z)) (mul_nonneg hp (wp y)) (mul_nonneg hp (wp x)) (parity a b c x y z)
    exact pr.trans_eq (by dsimp only [G,mon];ring)
  let D:=8*(L*H*h^10)
  have every(x y z:Ω):|m.diffR z (m.diffR y (m.diffR x f)) o|≤D*G (x,y,z):=
    (three_signed_pointwise m (sf.of_le (by decide)) x y z o (fun a b c=>per a b c x y z)).trans_eq (by ring)
  have integ:=three_nested_bound μ (fun x y z=>m.diffR z (m.diffR y (m.diffR x f)) o) _ (iG.const_mul D) every
  rw [integral_const_mul,vG] at integ
  change |retainedIntegral μ m 3 f o| ≤ D*(3*M 3^2*M 4) at integ
  have ir:=retained_interpolation μ W wp wi
  have main:=(retained_sixth_budget (n:=n) hp sc (pos 2) (pos 3) (pos 4) (pos 5) (pos 6) ir.1 ir.2.1 ir.2.2).2.2
  have scaled:=mul_le_mul_of_nonneg_left main (show 0≤8*L*H by positivity)
  exact (mul_le_mul_of_nonneg_left integ (Nat.cast_nonneg _)).trans (by convert scaled using 1 <;> dsimp only [D,M] <;> ring)

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.retained_third_price
