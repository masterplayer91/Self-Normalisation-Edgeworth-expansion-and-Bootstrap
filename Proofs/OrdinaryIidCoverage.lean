import OrdinaryIidFold
open MeasureTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification

/-- Quantitative same-sample transfer for the ordered ordinary bootstrap.
The half anti-concentration needed to charge the fitted cutoff is proved from
the row variance and third absolute moment. No Gaussian or continuity
assumption on either half's distribution is used. -/
theorem fitted_iid_coverage {p m k:ℕ} [NeZero p] [NeZero (m+k)] (P:RowLaw p)
    (Y:Fin p→Vec p→ℝ)(b v t:Fin p→ℝ)(h s K J α a:ℝ)
    (hp:0<h)(sp:0<s)(ap:0<α)(pa:0<a)(ab:a≤1)
    (hm:α≤(m:ℝ)*h^2)(hk:α≤(k:ℝ)*h^2)
    (me:∀j,Measurable (Y j))
    (mom:∀j,let μ:=(P:Measure (Vec p))
      Integrable (fun x=>Y j x-b j) μ ∧ Integrable (fun x=>(Y j x-b j)^2) μ ∧
      Integrable (fun x=>|Y j x-b j|^3) μ ∧ (∫x,Y j x-b j ∂μ)=0 ∧
      s≤v j ∧ v j≤K ∧ (∫x,(Y j x-b j)^2 ∂μ)=v j ∧ (∫x,|Y j x-b j|^3 ∂μ)≤J)
    (w:Rows m p→ℝ)(w':Rows k p→ℝ)(q d:Rows m p×Rows k p→ℝ)(bad:Set (Rows m p×Rows k p)):
    let μ:=(P:Measure (Vec p)); let M:=Measure.pi (fun _:Fin m=>μ); let N:=Measure.pi (fun _:Fin k=>μ)
    let sum(r:ℕ)(j:Fin p)(x:Rows r p):=h*∑i,Y j (x i)
    let data:=glue (X:=Vec p) m k
    let A:=2*sqrt (Real.pi/(α*s/4))
    Measurable w→Measurable w'→Integrable w M→Integrable w' N→(∀x,0≤w x)→(∀y,0≤w' y)→
    (∀z∉bad,empirical (data z) {y|maximum .upper y≤q z-d z}<a ∧
       a≤empirical (data z) {y|maximum .upper y≤q z+d z})→
    (∀z∉bad,∀j,0<columnNorm (data z) j)→
    (∀z∉bad,∀j,
       |(h*∑i,data z i j - h*columnNorm (data z) j*q z) -
             (sum m j z.1+sum k j z.2-t j)| + h*columnNorm (data z) j*d z ≤ w z.1+w' z.2)→
    |coverage P (empiricalSingle (n:=m+k) .upper) a-a|≤
      |(M.prod N).real {z|∀j,sum m j z.1+sum k j z.2≤t j}-a|+(M.prod N).real bad+
      (p:ℝ)*(4*A*((∫x,w x ∂M)+(∫y,w' y ∂N))+2*A*h*(sqrt K+16*J/s)):=by
  intro μ M N S data A mw mw' iw iw' pw pw' rank den lin
  letI : IsProbabilityMeasure μ:=P.2
  letI : IsProbabilityMeasure M:=Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure N:=Measure.pi.instIsProbabilityMeasure _
  have ms (r j):Measurable (S r j):=by dsimp only [S];fun_prop
  have bound(r:ℕ)(port:α≤(r:ℝ)*h^2)(j T len)(wl:0≤len):
      (Measure.pi (fun _:Fin r=>μ)).real {z| |S r j z-T|≤len} ≤
      (2*A)*len + A*h*(sqrt K+16*J/s):=by
    obtain ⟨i₁,i₂,i₃,ze,sv,vK,cv,m3⟩:=mom j
    exact uncentered_iid_strip μ (Y j) (b j) (me j) i₁ i₂ i₃ ze sp sv vK cv m3 hp ap r port T len wl
  apply (fitted_fold_coverage M N P data (glue_preserves μ m k) (S m) (S k) w w' t a h (2*A)
    (A*h*(sqrt K+16*J/s)) pa ab hp q d bad (ms m) (ms k) mw mw' iw iw' pw pw' (bound m hm) (bound k hk) rank den lin).trans_eq
  ring
end SelfNormalized.OrdinaryCLT
