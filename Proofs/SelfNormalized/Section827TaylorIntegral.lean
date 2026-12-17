import SelfNormalized.Section827TaylorPoly
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u v w : ℝ} {x y : ℂ}


namespace Scaled
open Complex (I)

theorem bounded_run (law:runPair ν r):matching ν 4:=
  run_matching (law.elim (fun h=>.inl h.1) (fun h=>.inr h.1))

theorem pow_moment (law:runPair ν r) (k:ℕ):
    Integrable (fun w:ℝ=>(↑(w^k):ℂ)) (ν:Measure ℝ):=by
  apply Integrable.ofReal (f:=fun w:ℝ=>w^k)
  apply (integrable_const (μ:=(ν:Measure ℝ)) ((4:ℝ)^k)).mono' (by fun_prop)
  filter_upwards [(bounded_run law).2.1] with w hw
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hw _

theorem odd_integral (law:runPair ν r) (s t:ℝ):
    Integrable (oddPoly s t) (ν:Measure ℝ) ∧ (∫w,oddPoly s t w ∂(ν:Measure ℝ))=oddSymbol s t:=by
  obtain ⟨_,_,m₁,_,m₃⟩:=bounded_run law
  have wi:Integrable (fun w:ℝ=>(w:ℂ)) (ν:Measure ℝ):=by simpa only [pow_one] using pow_moment law 1
  have l:=wi.const_mul (linearCoeff s t)
  have r:=(pow_moment law 3).const_mul (oddSymbol s t)
  refine ⟨l.add r,?_⟩
  unfold oddPoly
  rw [integral_add l r,integral_const_mul,integral_const_mul,integral_complex_ofReal,
    integral_complex_ofReal,m₁,m₃]
  simp

theorem even_integral (law:runPair ν r) (s t:ℝ):
    Integrable (evenPoly s t) (ν:Measure ℝ) ∧
    (∫w,evenPoly s t w ∂(ν:Measure ℝ))=gaussPoly s+evenSymbol r s t:=by
  have m₂:=(bounded_run law).2.2.2.1
  have m₄:=Heat.runPair_moment law
  have i:=integrable_const (μ:=(ν:Measure ℝ)) (constCoeff t)
  have j:=(pow_moment law 2).const_mul (squareCoeff s t)
  have l:=(pow_moment law 4).const_mul (quarticCoeff s t)
  have g:Integrable (fun w:ℝ=>constCoeff t+squareCoeff s t*(↑(w^2):ℂ)) (ν:Measure ℝ):=i.add j
  refine ⟨g.add l,?_⟩
  unfold evenPoly
  rw [integral_add g l,integral_add i j,integral_const_mul,integral_const_mul,
      integral_complex_ofReal,integral_complex_ofReal,m₂,m₄,integral_const,
      measureReal_univ_eq_one,one_smul,Complex.ofReal_one,mul_one,even_coeff]

theorem wave_int (ν:ProbabilityMeasure ℝ) (s t:ℝ):
    Integrable (wave s t) (ν:Measure ℝ):=by
  refine (integrable_const (μ:=(ν:Measure ℝ)) (1:ℝ)).mono'
    (show Measurable (wave s t) by unfold wave quadPhase;fun_prop).aestronglyMeasurable ?_
  exact ae_of_all _ fun w=>(Complex.norm_exp_ofReal_mul_I _).le

theorem odd_integrated (law:runPair ν r) (hs:|s|≤u) (ht:|t|≤u^2):
    ‖(phi (ν:Measure ℝ) (quadPhase s t) - phi (ν:Measure ℝ) (quadPhase (-s) t))/2 -
      oddSymbol s t‖≤24*(5*u)^5:=by
  let μ:=(ν:Measure ℝ)
  obtain ⟨i,eq⟩:=odd_integral law s t
  have z:Integrable (fun w=>(wave s t w-wave (-s) t w)/2) μ:=
    ((wave_int ν s t).sub (wave_int ν (-s) t)).div_const _
  change ‖((∫w,wave s t w ∂μ)-(∫w,wave (-s) t w ∂μ))/2-oddSymbol s t‖≤_
  rw [←integral_sub (wave_int ν s t) (wave_int ν (-s) t),←integral_div,
    ←eq,←integral_sub z i]
  refine (norm_integral_le_of_norm_le_const (C:=24*(5*u)^5) ?_).trans ?_
  · filter_upwards [(bounded_run law).2.1] with w hw
    exact (wave_bounds hs ht hw).1
  simp

theorem even_integrated (law:runPair ν r) (hs:|s|≤u) (ht:|t|≤u^2):
    ‖(phi (ν:Measure ℝ) (quadPhase s t) + phi (ν:Measure ℝ) (quadPhase (-s) t))/2 -
      (gaussPoly s+evenSymbol r s t)‖≤32*(5*u)^6:=by
  let μ:=(ν:Measure ℝ)
  obtain ⟨i,eq⟩:=even_integral law s t
  have z:Integrable (fun w=>(wave s t w+wave (-s) t w)/2) μ:=
    ((wave_int ν s t).add (wave_int ν (-s) t)).div_const _
  change ‖((∫w,wave s t w ∂μ)+(∫w,wave (-s) t w ∂μ))/2-(gaussPoly s+evenSymbol r s t)‖≤_
  rw [←integral_add (wave_int ν s t) (wave_int ν (-s) t),←integral_div,
    ←eq,←integral_sub z i]
  refine (norm_integral_le_of_norm_le_const (C:=32*(5*u)^6) ?_).trans ?_
  · filter_upwards [(bounded_run law).2.1] with w hw
    exact (wave_bounds hs ht hw).2
  simp
end Scaled
#print axioms Scaled.odd_integrated
#print axioms Scaled.even_integrated

end SelfNormalized.TwoRunBounds
end
