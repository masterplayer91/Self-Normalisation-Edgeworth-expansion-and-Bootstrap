import UnequalFaceCharge
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open EmpiricalMarks EmpiricalActual EmpiricalBand
/-- A scalar block of m rows normalized at the full sample rate h: the finite
frequency gap gives a floor 1/m even for an entirely discrete empirical law. -/
theorem primitive_half_strip {b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f:Ω→ℝ)(fm:Measurable f)(m:ℕ)(hm:0<m){h R:ℝ},1/2≤h*sqrt (m:ℝ)→
    2*b≤R→(m:ℝ)^2≤2*R→(∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    ∀a w:ℝ,0≤w→(Measure.pi (fun _:Fin m=>μ)).real {x| |h*(∑i,f (x i))-a|≤w}≤C*(w+(m:ℝ)⁻¹):=by
  let c:=(1-ρ^2)/(8*b^2)
  let A:=Real.exp (1/2)*(Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/c)
  let B:=Real.exp (1/2)*((c*b^2)⁻¹+2*Real.exp 8)
  have cp:0<c:=by dsimp [c];exact div_pos (by nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+ρ by linarith)]) (by positivity)
  have ap:0<A:=by dsimp [A];positivity
  have bp':0<B:=by dsimp [B];positivity
  refine ⟨4*A+B,by positivity,?_⟩
  intro Ω _ μ _ f fm m hm h R scale bR mR gap a w wp
  let η:=μ.map f
  letI:IsProbabilityMeasure η:=isProbabilityMeasure_map fm.aemeasurable
  let P:=Measure.pi (fun _:Fin m=>μ)
  have np:0<(m:ℝ):=by exact_mod_cast hm
  let s:=h*sqrt (m:ℝ)
  have sp:0<s:=by dsimp [s];linarith
  let z:=w/s
  have zp:0≤z:=div_nonneg wp sp.le
  have z2:z≤2*w:=by
    apply (div_le_iff₀ sp).2
    change 1/2≤s at scale
    nlinarith only [mul_le_mul_of_nonneg_right scale wp]
  have hp:MeasurePreserving (numerator (m:=m) f) P (sumLaw η m):=by
    have pr (_:Fin m):MeasurePreserving f μ η:=⟨fm,rfl⟩
    have pz:MeasurePreserving (rawU (n:=m)) (Measure.pi (fun _:Fin m=>η)) (sumLaw η m):=⟨by unfold rawU;fun_prop,rfl⟩
    exact pz.comp (measurePreserving_pi (fun _:Fin m=>μ) (fun _:Fin m=>η) (f:=fun _=>f) pr)
  have gp(t:ℝ)(lo:b≤|t|)(hi:|t|≤R):‖charFun η t‖≤ρ:=by
    dsimp [η];rw [charFun_apply_real,integral_map fm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
    simpa only [Cramer.phi,Complex.ofReal_mul] using gap t lo hi
  let T:={x:ℝ| |x+(-(a/s))-(0:ℝ)|≤z}
  have mt:MeasurableSet T:=by unfold T;apply measurableSet_le _ measurable_const;fun_prop
  have inc:{x:Fin m→Ω| |h*(∑i,f (x i))-a|≤w}⊆numerator f ⁻¹' T:=by
    intro x hx;change |numerator f x + -(a/s)-0|≤z
    have y:s*numerator f x=h*(∑i,f (x i)):=by
      unfold s numerator;field_simp [ne_of_gt (sqrt_pos.2 np)];ring
    have eq:numerator f x+ -(a/s)-0=(h*(∑i,f (x i))-a)/s:=by
      rw [←y];field_simp;ring
    rw [eq,abs_div,abs_of_pos sp];exact div_le_div_of_nonneg_right hx sp.le
  have u:=scalar_iid_moving_strip η m hm b R ρ bp bR r0 r1 gp (fun _=>0) 0 (-(a/s)) z (1/(m:ℝ))
    (by norm_num) (by norm_num) zp (by positivity) (by intros;simp)
  have fl:=FittedTaylor.face_floor m hm c (b/2) (2*R) cp (by linarith) mR
  rw [show 2*(b/2)=b by ring,show 2*R/2=R by ring] at fl
  apply (measureReal_mono (μ:=P) inc).trans
  have eqm:P.real (numerator f ⁻¹' T)=(sumLaw η m).real T:=by
    rw [←hp.map_eq,map_measureReal_apply hp.measurable mt]
  rw [eqm]
  apply u.trans
  change Real.exp (1/2)*((sqrt (2*π))⁻¹*((2*z/(1-0)+1/(m:ℝ))*sqrt (π/c))+Real.exp (-c*((m:ℝ)*b^2))+2*Real.exp 8/Real.exp (4*(1/(m:ℝ)*(R*sqrt (m:ℝ)))))≤_
  have eq:Real.exp (1/2)*((sqrt (2*π))⁻¹*((2*z/(1-0)+1/(m:ℝ))*sqrt (π/c))+Real.exp (-c*((m:ℝ)*b^2))+2*Real.exp 8/Real.exp (4*(1/(m:ℝ)*(R*sqrt (m:ℝ)))))=
      A*(2*z+(m:ℝ)⁻¹)+Real.exp (1/2)*(Real.exp (-c*((m:ℝ)*b^2))+2*Real.exp 8/Real.exp (4*(1/(m:ℝ)*(R*sqrt (m:ℝ))))):=by dsimp [A];ring
  rw [eq]
  have bfl:=mul_le_mul_of_nonneg_left fl (Real.exp_pos (1/2)).le
  rw [show Real.exp (1/2)*(((c*b^2)⁻¹+2*Real.exp 8)/(m:ℝ))=B*(m:ℝ)⁻¹ by dsimp [B];ring] at bfl
  nlinarith only [mul_le_mul_of_nonneg_left z2 ap.le,bfl,mul_nonneg ap.le (inv_nonneg.mpr np.le),mul_nonneg bp'.le wp,
    show Real.exp (1/2)*((c*b^2)⁻¹+2*Real.exp 8)/(m:ℝ)=B*(m:ℝ)⁻¹ by dsimp [B];ring]

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.primitive_half_strip
