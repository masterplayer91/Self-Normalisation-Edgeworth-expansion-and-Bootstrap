import IndependentUniformLaw
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set Filter
open scoped BigOperators

def scalarSkew (μ:Measure ℝ):ℝ:=∫t:ℝ,t^3 ∂μ

/-- The precise one-dimensional moderate-range input. The two row orientations
only require the strictly positive tail and the reflected closed tail. -/
def marginalRelative (n:ℕ)(μ:Measure ℝ)(strict:Bool)(q C c:ℝ):Prop:=
  ∀x:ℝ,0≤x→ rowU q n*(1+x)^q≤c→(scalarSkew μ≠0→ rowW 1 n*(1+x)^3≤c)→
    |scalarMass n μ (if strict then Ioi x else Ici x)-(1-gaussianCdf x)+
      (√(n:ℝ))⁻¹*skewFace (scalarSkew μ) x|≤
      C*(rowU q n*(1+x)^q+rowV (scalarSkew μ) n*(1+x)^6)*(1-gaussianCdf x)

theorem scalarSkewBound {p:ℕ}(P:RowLaw p)(μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ){q M:ℝ}(hq:3≤q)(mom:momentBound P q M)(i:Fin p):
    |scalarSkew (μ i)|≤1+M:=by
  have t:=norm_integral_le_integral_norm (μ:=μ i) (fun x:ℝ=>x^3)
  rw [Real.norm_eq_abs] at t
  have push:=evalIntegral μ i (fun x:ℝ=>|x|^3)
  have m:=((cubicMomentBound P hq mom) i).2
  rw [pop] at m
  simp only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at m
  simp only [Real.norm_eq_abs,abs_pow] at t
  exact t.trans (push.symm.trans_le m)

theorem scalarCriterion {q M κ K C c:ℝ}(q3:3<q)(q4:q≤4)(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (C0:0≤C)(c0:0<c):
    ∃D:ℝ,0<D ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)],
    (P:Measure (Vec p))=Measure.pi μ→standardRows P→momentBound P q M→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→
    (∀i,marginalRelative n (μ i) true q C c ∧ marginalRelative n (reflected (μ i)) false q C c)→
    ∀z:ℝ,z=0∨z=1→(z=0→∀i,scalarSkew (μ i)=0)→
    ∀B:Set (Vec p),isRectangle B→|rectangleMass P n B-expansion P A B 2 n|≤D*errorScale q z n p:=by
  let Γ:=1+M
  have G1:1≤Γ:=by dsimp [Γ];linarith
  let J:=1+exp 2*Γ+C*(1+Γ^2)
  have j1:1≤J:=by dsimp [J];nlinarith [mul_nonneg (exp_pos 2).le (by linarith : 0≤Γ),mul_nonneg C0 (sq_nonneg Γ)]
  have jC:C≤J:=by dsimp [J];nlinarith [mul_nonneg (exp_pos 2).le (by linarith : 0≤Γ),mul_nonneg C0 (sq_nonneg Γ)]
  have jG:C*Γ^2≤J:=by dsimp [J];nlinarith [mul_nonneg (exp_pos 2).le (by linarith : 0≤Γ)]
  have jg:exp 2*Γ≤J:=by dsimp [J];nlinarith [mul_nonneg C0 (sq_nonneg Γ)]
  obtain ⟨D,Dp,h⟩:=lawOfScalarRelative (D:=J) q3 q4 M0 kp Kp (by linarith) c0
  refine ⟨D,Dp,?_⟩
  intro n p hn hp P A μ ip pop std mom sp fac scalar z zz zzero
  have z0:0≤z:=by rcases zz with rfl|rfl <;> norm_num
  have gabs (i):|scalarSkew (μ i)|≤Γ*z:=by
    rcases zz with rfl|rfl
    · simp [zzero rfl i]
    · simpa using scalarSkewBound P μ pop q3.le mom i
  apply h n p hn hp P A μ pop std mom sp fac z zz
  · intro i;change exp 2*|scalarSkew (μ i)|≤J*z
    calc _≤exp 2*(Γ*z):=mul_le_mul_of_nonneg_left (gabs i) (exp_pos 2).le
         _≤_:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right jg z0
  intro i x small
  let f:=fun y=>rowBudget q (J*rowU q n) (J*rowV z n) (J*rowW z n) y
  have u0:0≤rowU q n:=by unfold rowU;positivity
  have v0:0≤rowV z n:=by unfold rowV;positivity
  have w0:0≤rowW z n:=by unfold rowW;positivity
  have J0:0≤J:=by linarith
  have core (a:Measure ℝ)(strict:Bool)(s:marginalRelative n a strict q C c)(m:|scalarSkew a|≤Γ*z)
      (y:ℝ)(y0:0≤y)(small:f y≤c):
      |scalarMass n a (if strict then Ioi y else Ici y)-(1-gaussianCdf y)+
          (√(n:ℝ))⁻¹*skewFace (scalarSkew a) y|≤rowBudget q (J*rowU q n) (J*rowV z n) 0 y*(1-gaussianCdf y):=by
    have up:0≤rowU q n*(1+y)^q:=by positivity
    have vp:0≤rowV z n*(1+y)^6:=by positivity
    have wp:0≤rowW z n*(1+y)^3:=by positivity
    dsimp only [f,rowBudget] at small
    rw [abs_of_nonneg y0] at small
    have ua:rowU q n*(1+y)^q≤c:=by nlinarith [mul_nonneg (sub_nonneg.mpr j1) up,mul_nonneg J0 vp,mul_nonneg J0 wp]
    have wa (an:scalarSkew a≠0):rowW 1 n*(1+y)^3≤c:=by
      have ze:z=1:=by rcases zz with rfl|h;exfalso;apply an;apply abs_nonpos_iff.mp;simpa using m;exact h
      rw [show rowW 1 n=rowW z n by rw [ze]]
      nlinarith [mul_nonneg (sub_nonneg.mpr j1) wp,mul_nonneg J0 up,mul_nonneg J0 vp]
    apply (s y y0 ua wa).trans (mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (GcdfUnit _).2))
    have sq:=pow_le_pow_left₀ (abs_nonneg _) m 2
    rw [sq_abs,mul_pow] at sq
    have cv: C*rowV (scalarSkew a) n≤J*rowV z n:=by
      dsimp [rowV];calc C*(scalarSkew a^2/n)≤C*((Γ^2*z^2)/n):=by gcongr
                       _=C*Γ^2*(z^2/n):=by ring
                       _≤_:=mul_le_mul_of_nonneg_right jG (by positivity)
    have cu:=mul_le_mul_of_nonneg_right jC up
    have cw:=mul_le_mul_of_nonneg_right cv (show (0:ℝ)≤(1+y)^6 by positivity)
    unfold rowBudget;rw [abs_of_nonneg y0];nlinarith only [cu,cw]
  apply scalarToCDF (μ i) (H:=|x|) _ _ x le_rfl
  · intro y y0 yh;apply core (μ i) true (scalar i).1 (gabs i) y y0
    apply le_trans _ small
    simpa only [f,rowBudget,abs_abs] using budgetMono (q:=q) (u:=J*rowU q n) (v:=J*rowV z n) (w:=J*rowW z n)
      (by linarith) (mul_nonneg J0 u0) (mul_nonneg J0 v0) (mul_nonneg J0 w0)
      (show |y|≤|x| by rwa [abs_of_nonneg y0]) (abs_nonneg x)
  · intro y y0 yh;apply core (reflected (μ i)) false (scalar i).2 (by simpa [scalarSkew,reflectCubic] using gabs i) y y0
    apply le_trans _ small
    simpa only [f,rowBudget,abs_abs] using budgetMono (q:=q) (u:=J*rowU q n) (v:=J*rowV z n) (w:=J*rowW z n)
      (by linarith) (mul_nonneg J0 u0) (mul_nonneg J0 v0) (mul_nonneg J0 w0)
      (show |y|≤|x| by rwa [abs_of_nonneg y0]) (abs_nonneg x)

end SelfNormalized.IndependentExpansion
