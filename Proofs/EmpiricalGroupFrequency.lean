import EmpiricalHalfScatter
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open SelfNormalized.EmpiricalDensity
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The row normalization uses the total sample, whereas the good regular block
can have any size. The law here is the actual sum of iid rows in that block. -/
def groupLaw (μ:Measure V)(m:ℕ)(h:ℝ):Measure V:=
  (Measure.pi (fun _:Fin m=>μ)).map (fun x=>h • ∑i,x i)

theorem char_group (μ:Measure V)[IsProbabilityMeasure μ]{m:ℕ}(hm:0<m)(h:ℝ)(v:V):
    charFun (groupLaw μ m h) v=charFun (liftSumLaw μ m) ((h*sqrt m) • v):=by
  let P:=Measure.pi (fun _:Fin m=>μ)
  let f:=fun x:Fin m→V=>h • ∑i,x i
  let g:=fun x:Fin m→V=>(sqrt m)⁻¹ • ∑i,x i
  have mf:Measurable f:=by dsimp [f];fun_prop
  have mg:Measurable g:=by dsimp [g];fun_prop
  change charFun (P.map f) v=charFun (P.map g) ((h*sqrt m) • v)
  have cont(w:V):Continuous (fun y:V=>Complex.exp ((⟪y,w⟫:ℂ)*Complex.I)):=by fun_prop
  rw [charFun_apply,charFun_apply,integral_map mf.aemeasurable (cont _).aestronglyMeasurable,integral_map mg.aemeasurable (cont _).aestronglyMeasurable]
  apply integral_congr_ae;filter_upwards with x;congr 2
  change ((⟪f x,v⟫:ℝ):ℂ)=((⟪g x,(h*sqrt m) • v⟫:ℝ):ℂ)
  push_cast;norm_cast
  dsimp [f,g];rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_right]
  have r:0<sqrt m:=Real.sqrt_pos.mpr (by exact_mod_cast hm)
  field_simp;ring

theorem group_finite_band (μ:Measure V)[IsProbabilityMeasure μ]{m:ℕ}(hm:0<m)
    {h b D ρ:ℝ}(hp:0<h)(hb:0<b)(hD:2*b≤D)(rp:0≤ρ)(rr:ρ<1)
    (gap:∀w:V,b≤‖w‖→‖w‖≤D→‖charFun μ w‖≤ρ)(v:V)(inband:h*‖v‖≤D) :
    ‖charFun (groupLaw μ m h) v‖≤
      Real.exp (-((1-ρ^2)/(8*b^2))*(m:ℝ)*min (h^2*‖v‖^2) (b^2)):=by
  have mr:0≤(m:ℝ):=by positivity
  have nrm:‖(h*sqrt m) • v‖=sqrt m*(h*‖v‖):=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤h*sqrt m)];ring
  have band:‖(h*sqrt m) • v‖≤D*sqrt m:=by rw [nrm,mul_comm D];exact mul_le_mul_of_nonneg_left inband (sqrt_nonneg _)
  have l:=lift_iid_finite_band μ m hm b D ρ hb hD rp rr gap _ band
  rw [char_group μ hm h v];apply l.trans_eq;congr 1
  rw [nrm,mul_pow,Real.sq_sqrt mr,mul_pow,←mul_min_of_nonneg _ _ mr];ring

end SelfNormalized.EmpiricalOrdinary
