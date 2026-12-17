import SixthRandomWidth
import QuarticHybridContinuation

open MeasureTheory Real Set Function
open scoped BigOperators ContDiff Classical NNReal
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open BootstrapInterpolation
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

/-- A small-loaded fitted threshold has a transverse original-numerator
direction, independently of all the other sample moments. -/
theorem fitted_face_transverse (q:E→L[ℝ]ℝ)(v:E)(unit:q v=1)(g:E→ℝ){L:ℝ≥0}(gl:LipschitzWith L g)
    (D:E→L[ℝ]E)(a:E)(small:(L:ℝ)*‖D v‖≤1/2):
    let F:=fun x=>q x-g (a+D x)
    ∀(x:E)(s:ℝ),0≤s → F x+s/2≤F (x+s • v):=by
  intro F x s sp
  have lip:=gl.dist_le_mul (a+D (x+s • v)) (a+D x)
  rw [Real.dist_eq,dist_eq_norm,map_add,map_smul,show a+(D x+s • D v)-(a+D x)=s • D v by abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg sp] at lip
  have su:=mul_le_mul_of_nonneg_left small sp
  dsimp only [F];rw [map_add,map_smul,smul_eq_mul,unit,mul_one,map_add,map_smul]
  nlinarith only [(abs_le.mp lip).2,su,mul_left_comm (L:ℝ) s ‖D v‖]

/-- The same translated smooth approximation used for row replacement also
pays the fitted shell. It is required for just one closed face at level zero.
The true iid block may be discrete. -/
theorem translated_half_block_strip (P:Measure E)[IsProbabilityMeasure P](k r:ℕ)(one:1≤r)
    (F:E→ℝ)(mF:Measurable F)(v:E)(vn:‖v‖≤1)(mono:∀x:E,∀s:ℝ,0≤s→F x+s/2≤F (x+s • v))
    {ε H:ℝ}(ep:0<ε)(hp:0≤H)
    (reg:RegularApprox (E:=E) r ε H ((step P)^[k] (indicatorTest {y|F y≤0} (measurableSet_le mF measurable_const)))):
    ∀(a:E)(u:ℝ),0≤u→(Measure.pi (fun _:Fin k=>P)).real {y| |F (a+∑i,y i)|≤u}≤
       4*H*u+(2+2*H)*ε:=by
  intro a u up
  let S:={z:E|F z≤0}
  let Q:=Measure.pi (fun _:Fin k=>P)
  let d:=2*u+ε
  have dp:0<d:=by dsimp only [d];linarith only [ep,up]
  have sm:MeasurableSet S:=measurableSet_le mF measurable_const
  let pre:=fun t:E=>{y:Fin k→E|t+∑i,y i∈S}
  let left:=a+(-d) • v;let right:=a+d • v
  have low (z:E):F (a+(-d) • v+z)+d/2≤F (a+z):=by
    have m:=mono (a+(-d) • v+z) d dp.le
    rw [show a+(-d) • v+z+d • v=a+z by rw [neg_smul];abel] at m
    exact m
  have high (z:E):F (a+z)+d/2≤F (a+d • v+z):=by simpa only [add_right_comm a z (d • v)] using mono (a+z) d dp.le
  have sub:pre right⊆pre left:=by
    intro y hy
    change F (a+d • v+∑i,y i)≤0 at hy
    change F (a+(-d) • v+∑i,y i)≤0
    have h0:0≤d/2:=(half_pos dp).le
    exact (le_add_of_nonneg_right h0).trans ((low _).trans ((le_add_of_nonneg_right h0).trans ((high _).trans hy)))
  have incl: {y:Fin k→E| |F (a+∑i,y i)|≤u}⊆pre left\pre right:=by
    intro y mem
    change |F (a+∑i,y i)|≤u at mem
    change F (a+(-d) • v+∑i,y i)≤0 ∧ ¬F (a+d • v+∑i,y i)≤0
    dsimp only [d] at low high ⊢
    exact ⟨by linarith only [low (∑i,y i),(abs_le.mp mem).2,ep],by linarith only [high (∑i,y i),(abs_le.mp mem).1,ep]⟩
  have eq (t:E) : ((step P)^[k] (indicatorTest S sm)).value t=Q.real (pre t):=iid_event P S sm k t
  obtain ⟨g,approx,regular,bd⟩:=reg
  have er(t:E):|Q.real (pre t)-g.value t|≤ε:=by rw [←eq t];exact approx t
  have dv(t:E):‖fderiv ℝ g.value t‖≤H:=by
    have der:=bd 1 one t
    have ident:‖iteratedFDeriv ℝ 1 g.value t‖=‖fderiv ℝ g.value t‖:=by
      simpa only [iteratedFDerivWithin_univ,fderivWithin_univ] using norm_iteratedFDerivWithin_one (𝕜:=ℝ) (x:=t) g.value uniqueDiffWithinAt_univ
    rwa [ident] at der
  have smooth:ContDiff ℝ 1 g.value:=regular.of_le (by exact_mod_cast one)
  have lips:|g.value left-g.value right|≤H*‖left-right‖:=by
    exact (convex_univ (𝕜:=ℝ) (E:=E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>smooth.differentiable (by norm_num) z) (fun z _=>dv z) (mem_univ right) (mem_univ left)
  have spread:‖left-right‖≤2*d:=by
    have id:left-right=(-2*d) • v:=by dsimp only [left,right];rw [show -2*d=(-d)-d by ring,sub_smul];abel
    rw [id,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by nlinarith only [dp]:-2*d≤0)]
    nlinarith only [mul_le_mul_of_nonneg_left vn (show 0≤2*d by linarith only [dp])]
  have val:=lips.trans (mul_le_mul_of_nonneg_left spread hp)
  have mb:MeasurableSet (pre right):=(show Measurable (fun y:Fin k→E=>right+∑i,y i) by fun_prop) sm
  have b:=measureReal_mono (μ:=Q) incl
  rw [measureReal_diff sub mb] at b
  change Q.real _≤_
  dsimp only [d] at val
  linarith only [b,(abs_le.mp (er left)).2,(abs_le.mp (er right)).1,(abs_le.mp val).2,mul_add H (4*u) (2*ε),mul_add (2:ℝ) (2*u) ε,add_mul (2:ℝ) (2*H) ε,mul_assoc H 4 u,mul_assoc H 2 ε,mul_comm H 4,mul_comm H 2,mul_assoc (2:ℝ) (2*u) H]
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.translated_half_block_strip
