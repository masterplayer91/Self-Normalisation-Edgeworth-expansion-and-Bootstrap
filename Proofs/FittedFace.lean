import FittedPhase
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FittedTaylor
open PolynomialBandShift EmpiricalFrequency EmpiricalMarks

/-- A primitive joint band for the actual row lift implies a moving-face
estimate uniform in the frozen observations and in the center of the fit.
Only the lifted marks appearing in the curvature need square moments. -/
theorem iid_smooth_face {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {k n:ℕ}(hn:0<n)(v:Fin k→Ω→ℝ)(vm:∀i,Measurable (v i))(m α:V k)(α1:‖α‖=1)
    (vi:∀i,MemLp (fun y=>v i y-m i) 2 μ)(v0:∀i,(∫ y,v i y-m i ∂μ)=0)
    (F:V k→ℝ)(L:V k→(V k→L[ℝ]ℝ))(B:V k→(V k→L[ℝ](V k→L[ℝ]ℝ)))
    (hf:∀w,HasFDerivAt F (L w) w)(hL:∀w,HasFDerivAt L (B w) w)
    (u:V k)(gradient:‖L u‖≤sqrt (n:ℝ)/2)
    (H z:ℝ)(hH:0≤H)(curvature:∀s,‖B s‖≤H)(hz:0≤z)
    (ω:(Fin n→Ω)→ℝ)(mw:Measurable ω)(iw:Integrable ω (Measure.pi (fun _:Fin n=>μ)))
    (pw:∀x,0≤ω x)
    (h₀ b R ρ:ℝ)(hp:0<h₀)(bp:0<b)(bR:8*b≤R)(r0:0≤ρ)(r1:ρ<1)
    (gap:∀t∈band b R,‖∫y,liftedPhase v t y ∂μ‖≤ρ):
    let P:=Measure.pi (fun _:Fin n=>μ)
    let c:=(1-ρ^2)/(8*(2*b)^2)
    let K:=Real.exp (1/2)*(Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/c)
    let E:=Real.exp (1/2)*(Real.exp (-c*(n*(2*b)^2))+2*Real.exp 8/Real.exp (4*(h₀*((R/2)*Real.sqrt n))))
    let y:=fun x=>∑i,α i*v i x
    let s:=fun i x=>v i x-m i
    (P.prod P).real {a:(Fin n→Ω)×(Fin n→Ω) |
      |(numerator y a.1+numerator y a.2)/2-
          F (u+(fun j=>(meanMark (s j) a.1+meanMark (s j) a.2)/2))|≤ z+ω a.1+ω a.2}≤
      2*(K*(((2*z+4*(∫x,ω x ∂P))+2*H*(∑j,(∫x,(s j x)^2 ∂μ)/(n:ℝ)))+h₀)+E):=by
  let d:=coeff (L u)
  have td(w:V k):|F (u+w)-F u-(∑j,d j*w j)|≤H*(∑j,(w j)^2):=by
    rw [←coeff_eval];exact tangent_cost F L B hf hL hH curvature u w
  have gd:=project_gap μ v m α d b R ρ bp hn α1 ((coeff_bound (L u)).trans gradient) gap
  exact iid_fitted_mark_face μ n hn (fun x=>∑i,α i*v i x) (fun i x=>v i x-m i)
     (by fun_prop) (fun i=>(vm i).sub measurable_const) vi v0
     (fun w=>F (u+w)) (F u) H z hH hz d td ω mw iw pw h₀ (2*b) (R/2) ρ hp (by linarith)
     (by linarith) r0 r1 gd

end SelfNormalized.FittedTaylor
