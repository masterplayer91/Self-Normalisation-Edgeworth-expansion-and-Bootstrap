import CoreCoordinates
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary OrdinaryCLT PolynomialBandShift
variable {p:ℕ}[NeZero p]{Ω:Type*}[MeasurableSpace Ω]

/-- Fixed annular constants before all parent laws. -/
theorem core_frequency {B κ:ℝ}(bp:0<B)(kp:0<κ):
    ∃b ρ:ℝ,0<b ∧ 0≤ρ ∧ ρ<1 ∧ ∀ν:Measure (EV p),∀[IsProbabilityMeasure ν],coreProperty ν B κ→
      ∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun ν u‖≤ρ:=by
  let b:=Real.pi/(4*B)
  have ub:0<b:=div_pos Real.pi_pos (by positivity)
  have freq:4*B*b≤Real.pi:=by dsimp [b];field_simp
  let θ:=4/Real.pi^2*κ*b^2
  have tp:0<θ:=by dsimp [θ];positivity
  refine ⟨b,sqrt (max 0 (1-θ)),ub,sqrt_nonneg _,?_,?_⟩
  · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (le_max_left 0 (1-θ)) (show max 0 (1-θ)<1 from max_lt (by norm_num) (by linarith))
  · intro ν _ core;exact (bounded_covariance_gap_explicit ν bp ub kp freq core.1 core.2.1 core.2.2).2.2

/-- Compile bounded true raw rows into bounded, recentered *actual* quadratic
face scores. All inputs regarding the core describe the original row or index
reservoir, never a fitted probability comparison. -/
theorem actual_face_core (μ:Measure Ω)[IsProbabilityMeasure μ]
    (P:RowLaw p)(std:standardRows P){M:ℝ}(mom:momentBound P 3 M)
    (X:Ω→V p)(xm:Measurable X)(Y:Ω→EV p)(ym:Measurable Y)(m:EV p)
    {B W κ h C:ℝ}(hp:0<h)(wp:0≤W)(cp:0≤C)(hw:h*W≤1)
    (raw:∀ᵐx ∂μ,‖X x‖≤W)(ident:∀ᵐx ∂μ,toEucl (X x)=Y x+m)
    (core:coreProperty (μ.map Y) B (κ/2))
    (L:Fin p→Fin p→Fin p→ℝ)(coef:∀j i k,|L j i k|≤C)
    (drift:let D:=h*(sqrt p*((p:ℝ)^2*C*(1+W^2)));32*D^2≤κ):
    let R:=fun x=>toEucl (faceRow P L h (X x))
    let D:=h*(sqrt p*((p:ℝ)^2*C*(1+W^2)))
    ∃c:EV p,coreProperty (μ.map (fun x=>R x-c)) (B+2*D) (κ/8):=by
  intro R D
  let g:=fun w:Ω=>(-h) • toEucl (faceCorrection P L (X w))
  have gm:Measurable g:=measurable_const.smul (toEucl_m.comp ((faceCorrection_meas P L).comp xm))
  have Rm:Measurable R:=toEucl_m.comp ((faceRow_meas P L h).comp xm)
  have gB:∀ᵐx ∂μ,‖g x‖≤D:=by
    filter_upwards [raw] with x xw
    dsimp only [g,D];rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hp]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (sup_bounds _).2.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply (faceCorrection_bound P L std mom cp coef (X x)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) xw 2) _) (by positivity)
  have bY:∀ᵐx ∂μ,‖Y x‖≤B:=(ae_map_iff ym.aemeasurable (measurableSet_le measurable_id.norm measurable_const)).mp core.1
  have cent(u:EV p):∫x,⟪Y x,u⟫ ∂μ=0:=by
    have a:=core.2.1 u;rw [integral_map ym.aemeasurable (show Continuous (fun z:EV p=>⟪z,u⟫) by fun_prop).measurable.aestronglyMeasurable] at a;exact a
  have lower(u:EV p):κ/2*‖u‖^2≤∫x,⟪Y x,u⟫^2 ∂μ:=by
    have a:=core.2.2 u;rw [integral_map ym.aemeasurable (show Continuous (fun z:EV p=>⟪z,u⟫^2) by fun_prop).measurable.aestronglyMeasurable] at a;exact a
  have fin:=perturb_core μ Y g ym gm bY gB cent lower drift
  let c:=m+corrMean μ g
  refine ⟨c,?_⟩
  have eq: (fun x=>R x-c)=ᵐ[μ] perturbed μ Y g:=by
    filter_upwards [raw,ident] with x xw base
    have maskEq:mask h (X x)=X x:=if_pos ((mul_le_mul_of_nonneg_left xw hp.le).trans hw)
    have row:R x=toEucl (X x)+g x:=by
      dsimp only [R,faceRow,g];rw [maskEq];ext j
      change X x j-h*faceCorrection P L (X x) j=X x j+-h*faceCorrection P L (X x) j;ring
    rw [row,base];dsimp only [perturbed,c];abel
  rw [Measure.map_congr eq];exact fin

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.actual_face_core
#print axioms SelfNormalized.EmpiricalReservoir.core_frequency
