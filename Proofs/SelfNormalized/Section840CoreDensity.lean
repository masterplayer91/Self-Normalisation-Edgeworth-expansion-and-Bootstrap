import SelfNormalized.Section840CoreBase
import SelfNormalized.Section839IntRange
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildCountSupport.Specification (correl)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
namespace EvenFit.Motion
open Section813
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
variable {α:Type*} [MeasurableSpace α]
theorem unit_int (μ:Measure α) [IsProbabilityMeasure μ] (f:α→ℂ) (fb:∀x,‖f x‖≤1) :
    ‖∫x,f x ∂μ‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (C:=1) (ae_of_all _ fb)).trans (by simp)
theorem contraction_bound (ν:Measure ℝ) [IsProbabilityMeasure ν] {d:ℝ}
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (dp:0<d)
    (band:∀r:ℝ,b≤|r| *d → |r|≤1 ∨ |r| *d≤2*b → ‖chf ν r‖≤ρ+cushion ρ) :
    ‖chf ν 1‖≤1-contraction b ρ*min 1 (d^2) := by
  have c:0<cushion ρ:=by unfold cushion;linarith
  have r:ρ+cushion ρ<1:=by unfold cushion;linarith
  have cp:=contraction_pos bp rn ru
  by_cases l:b≤d
  · have h:=band 1 (by simpa) (Or.inl (by simp))
    have s:contraction b ρ*min 1 (d^2)≤cushion ρ:=
      (mul_le_of_le_one_right cp.le (min_le_left ..)).trans (min_le_left ..)
    unfold cushion at h s;linarith
  · have sm:=small_from_cramer_range ν (div_pos bp dp) (add_nonneg rn c.le) r
      (fun y hy hz=>band y ((div_le_iff₀ dp).mp hy) (Or.inr ((le_div_iff₀ dp).mp
        (by rw [mul_div_assoc];exact hz)))) (s:=1)
      (by rw [abs_one,one_le_div dp];exact le_of_not_ge l)
    rw [one_pow,mul_one,div_pow] at sm
    refine sm.trans (sub_le_sub_left ?_ _)
    refine (mul_le_mul (show contraction b ρ≤(1-(ρ+cushion ρ)^2)/(8*b^2) from min_le_right ..)
      (min_le_right 1 (d^2)) (by positivity) (by nlinarith [cp, show contraction b ρ≤
      (1-(ρ+cushion ρ)^2)/(8*b^2) from min_le_right ..])).trans_eq ?_
    field_simp

def projection (J:Fin k ↪ Fin p) (u v:Vec k) (y:Vec p):=
    ∑j,(u j*y (J j)+v j*(y (J j))^2)

theorem project_chf (cr:projectedGap P m b ρ) (J:Fin k ↪ Fin p)
    (kp:0<k) (km:k≤m) (u v:Vec k) (r:ℝ) (br:b≤|r| *√(energy u)) (bp:0<b) :
    ‖chf ((P:Measure (Vec p)).map (projection J u v)) r‖≤ρ := by
  let S:=univ.map J
  let U:=Function.extend J (fun i=>r*u i) (fun _=>0)
  let V:=Function.extend J (fun i=>r*v i) (fun _=>0)
  have sm:S.card=k:=by simp [S]
  have gap:b^2≤∑j∈S,((U j)^2+(V j)^2):=by
    simp only [S,sum_map,U,V,J.injective.extend_apply]
    refine (pow_le_pow_left₀ bp.le br 2).trans ?_
    rw [mul_pow,sq_abs,sq_sqrt (e_non u),energy,mul_sum]
    apply sum_le_sum;intro j _
    rw [mul_pow];exact le_add_of_nonneg_right (sq_nonneg _)
  have e:=cr S (card_pos.mp (by omega)) (by omega) U V gap
  let R:=∑j,r*v j
  have f:Measurable (projection J u v):=by unfold projection;fun_prop
  have g:Measurable (fun t:ℝ=>Complex.exp (↑(r*t)*Complex.I)):=by fun_prop
  have id(y:Vec p):Complex.exp (Complex.I*((∑j∈S,(U j*y j+V j*(y j^2-1)):ℝ):ℂ)) =
      Complex.exp ((-R:ℝ)*Complex.I)*Complex.exp ((r*projection J u v y:ℝ)*Complex.I):=by
    have he:(∑j∈S,(U j*y j+V j*(y j^2-1)))= -R + r*projection J u v y:=by
      simp only [S,sum_map,U,V,J.injective.extend_apply,R,projection,mul_sum,←sum_neg_distrib,
        ←sum_add_distrib]
      apply sum_congr rfl;intro j _;ring
    rw [he,←Complex.exp_add,Complex.ofReal_add];ring_nf
  simp_rw [id] at e
  rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul] at e
  unfold chf
  rw [integral_map f.aemeasurable g.aestronglyMeasurable]
  exact e

def imag (t:ℝ):ℂ:=(t:ℂ)*Complex.I
def imagVec (t:Vec k):Fin k→ℂ:=fun j=>imag (t j)

theorem imag_re (t:ℝ):(imag t).re=0:=by simp [imag]
theorem imag_unit (t:ℝ):‖Complex.exp (imag t)‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem imag_norm (t:ℝ):‖imag t‖=|t|:=by simp [imag,norm_mul]

def linear (n:ℕ) (ε:ℝ) (t:Vec k) : Vec k:=fun j=>ε*t j/√n
def quadPart (n:ℕ) (s:ℝ) (t:Vec k) : Vec k:=fun j=> -s*t j/(2*n)
theorem energy_linear (n:ℕ) {ε:ℝ} (he:ε^2=1) (t:Vec k):
    energy (linear n ε t)=energy t/n := by
  simp only [energy,linear,div_pow,mul_pow,he,one_mul,sq_sqrt (Nat.cast_nonneg _),←sum_div]
def coef (n p:ℕ) (t:Vec k):= (∑j,t j)*√(logSize n p)
def freqBand (n:ℕ) (L b ρ coeff:ℝ) (t:Vec k) : Prop :=
  2*b*(|coeff/n| *(1+L)) ≤ cushion ρ * √(energy t/n) ∧ |coeff/n| *(1+L) ≤ cushion ρ


end EvenFit.Motion
end OrdinaryWildThreeHalves
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (score_abs)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
variable {w f:α→ℝ} {v:ℝ}

def oscillate (w f:α→ℝ) (r:ℝ) (x:α) :=
  (w x:ℂ)*Complex.exp ((↑(r*f x):ℂ)*Complex.I)

theorem normalize (wm:Measurable w) (wn:∀x,0≤w x) (wi:Integrable w μ)
    (wp:0<∫x,w x ∂μ) (fm:Measurable f) :
    ∃ν:ProbabilityMeasure ℝ,∀r:ℝ,
    (∫x,oscillate w f r x ∂μ) = ((∫x,w x ∂μ : ℝ):ℂ)*chf (ν:Measure ℝ) r := by
  let m:=∫x,w x ∂μ
  let l:=fun x=> w x/m
  have ln(x):0≤l x:=div_nonneg (wn x) wp.le
  have lm:Measurable l:=wm.div_const _
  let Q := μ.withDensity fun x=>ENNReal.ofReal (l x)
  haveI:IsProbabilityMeasure Q:=by
    constructor
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ←ofReal_integral_eq_lintegral_ofReal (wi.div_const m) (ae_of_all _ ln)]
    unfold m;rw [integral_div,div_self wp.ne',ENNReal.ofReal_one]
  refine ⟨⟨Q.map f,isProbabilityMeasure_map fm.aemeasurable⟩,fun r=>?_⟩
  have q:Measurable (fun t:ℝ=>Complex.exp (↑(r*t)*Complex.I)):=by fun_prop
  change _= (m:ℂ)*chf (Q.map f) r
  rw [chf,integral_map fm.aemeasurable q.aestronglyMeasurable]
  unfold Q
  rw [integral_withDensity_eq_integral_toReal_smul lm.ennreal_ofReal
    (ae_of_all μ (fun _=>ENNReal.ofReal_lt_top)),←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x=>?_ )
  dsimp only
  rw [ENNReal.toReal_ofReal (ln x),Complex.real_smul]
  unfold oscillate l
  rw [Complex.ofReal_div]
  have m0:(m:ℂ)≠0:=Complex.ofReal_ne_zero.mpr wp.ne'
  field_simp

theorem perturb_weight (wm:Measurable w) (wi:Integrable w μ) (fm:Measurable f)
    (small:(∫x,|w x-1| ∂μ)≤v) (r:ℝ) :
    ‖(∫x,oscillate w f r x ∂μ) - chf (μ.map f) r‖ ≤ v := by
  let e:=fun x=>Complex.exp (↑(r*f x)*Complex.I)
  have q:Measurable (fun t:ℝ=>Complex.exp (↑(r*t)*Complex.I)):=by fun_prop
  have em:Measurable e:=q.comp fm
  have ei:Integrable e μ:= (integrable_const (1:ℝ)).mono' em.aestronglyMeasurable
    (ae_of_all _ fun _=>(Complex.norm_exp_ofReal_mul_I _).le)
  have oi:Integrable (oscillate w f r) μ := by
    refine wi.abs.mono' (show AEStronglyMeasurable (oscillate w f r) μ by apply Measurable.aestronglyMeasurable;unfold oscillate;fun_prop) (ae_of_all _ fun x=>?_ )
    rw [oscillate,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [chf,integral_map fm.aemeasurable q.aestronglyMeasurable,←integral_sub oi ei]
  refine (norm_integral_le_of_norm_le (wi.sub (integrable_const 1)).abs
    (ae_of_all _ fun x=>?_ )).trans small
  change ‖(w x:ℂ)*e x-e x‖≤|w x-1|
  rw [←sub_one_mul,norm_mul,show ‖e x‖=1 from Complex.norm_exp_ofReal_mul_I _,
    mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

end OrdinaryWildThreeHalves.EvenFit.Signed
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (score_abs)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {α:Type*} [MeasurableSpace α] {w f H:α→ℝ} {Q:ProbabilityMeasure α}
theorem normalized (wm:Measurable w) (wn:∀x,0≤w x) (wi:Integrable w (Q:Measure α))
    (rn:0≤ρ) (ru:ρ<1) (small:(∫x,|w x-1| ∂(Q:Measure α))≤(1-ρ)/8)
    (fm:Measurable f) :
    ∃ν:ProbabilityMeasure ℝ,∀r:ℝ,
    (∫x,oscillate w f r x ∂(Q:Measure α)) =
        ((∫x,w x ∂(Q:Measure α) : ℝ):ℂ)*chf (ν:Measure ℝ) r ∧
    ‖chf (ν:Measure ℝ) r‖ ≤ ‖chf ((Q:Measure α).map f) r‖ + cushion ρ := by
  let m:ℝ:=∫x,w x ∂(Q:Measure α)
  have low:1-m≤(1-ρ)/8:=by
    have q:=integral_mono ((integrable_const 1).sub wi) (wi.sub (integrable_const 1)).abs
      (show (fun _=>1)-w ≤ fun x=>|w x-1| from fun x=>by
        change 1-w x≤|w x-1|;linarith [neg_le_abs (w x-1)])
    erw [integral_sub (integrable_const 1) wi,integral_const,measureReal_univ_eq_one,one_smul] at q
    exact q.trans small
  have mp:0<m:=by linarith
  obtain ⟨ν,e⟩:=normalize wm wn wi mp fm
  refine ⟨ν,fun r=>⟨e r,?_⟩⟩
  have t:=(norm_le_insert' _ _).trans (add_le_add le_rfl (perturb_weight wm wi fm small r))
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp] at t
  have z:‖chf (ν:Measure ℝ) r‖≤1:=unit_int _ _ (fun _=>(Complex.norm_exp_ofReal_mul_I _).le)
  have t':=mul_le_mul_of_nonneg_right low (norm_nonneg (chf (ν:Measure ℝ) r))
  unfold cushion
  nlinarith only [t,t',mul_le_mul_of_nonneg_left z (show 0≤(1-ρ)/8 by linarith),ru]

theorem dispersion (sc:Score Q H L) (fm:Measurable f) {d a:ℝ} (dp:0<d)
    (cr:∀r:ℝ,b≤|r| *d → ‖chf ((Q:Measure α).map f) r‖≤ρ)
    (lo:2*b*(|a| *(1+L))≤cushion (slack ρ)*d) (hi:|a| *(1+L)≤cushion (slack ρ))
    (r:ℝ) (br:b≤|r| *d) (hr:|r|≤1 ∨ |r| *d≤2*b) :
    ‖chf ((Q:Measure α).map (fun y=>f y+a*H y)) r‖≤ρ+cushion (slack ρ) := by
  let g:=fun y=>f y+a*H y
  have gm:Measurable g:=fm.add (sc.meas.const_mul a)
  have sub: (fun y=>g y-f y)=fun y=>a*H y:=by funext y;unfold g;ring
  have si:Integrable (fun y=>g y-f y) (Q:Measure α):=by rw [sub];exact sc.int.const_mul _
  have e:=chf_map_perturb (Q:Measure α) gm fm si r
  simp_rw [show ∀y,g y-f y=a*H y from fun y=>congrFun sub y] at e
  simp_rw [abs_mul] at e
  rw [integral_const_mul] at e
  refine (norm_le_insert' _ _).trans (add_le_add (cr r br) (e.trans ?_))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (score_abs sc)
    (abs_nonneg _)) (abs_nonneg _)).trans ?_
  have lp:0≤|a| *(1+L):=mul_nonneg (abs_nonneg _) ((integral_nonneg
    (fun _=>abs_nonneg _)).trans (score_abs sc))
  rcases hr with v|v
  · exact (mul_le_of_le_one_left lp v).trans hi
  · apply le_of_mul_le_mul_right _ dp
    exact (show _=|r| *d*(|a| *(1+L)) by ring).le.trans ((mul_le_mul_of_nonneg_right v lp).trans lo)



theorem weighted_gap (wm:Measurable w) (wn:∀x,0≤w x) (wi:Integrable w (Q:Measure α))
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (small:(∫x,|w x-1| ∂(Q:Measure α))≤(1-ρ)/8)
    (sc:Score Q H L) (fm:Measurable f) {d a:ℝ} (dn:0≤d)
    (cr:∀r:ℝ,b≤|r| *d → ‖chf ((Q:Measure α).map f) r‖≤ρ)
    (lo:2*b*(|a| *(1+L))≤cushion (slack ρ)*d) (hi:|a| *(1+L)≤cushion (slack ρ)) :
    ‖∫x,oscillate w (fun y=>f y+a*H y) 1 x ∂(Q:Measure α)‖ ≤
      (∫x,w x ∂(Q:Measure α)) * (1-Motion.contraction b (slack ρ)*min 1 (d^2)) := by
  let g:=fun y=>f y+a*H y
  obtain ⟨ν,eq⟩:=normalized wm wn wi rn ru small (fm.add (sc.meas.const_mul a))
  rw [(eq 1).1,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg wn)]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg wn)
  rcases dn.eq_or_lt with e|dp
  · rw [←e,zero_pow (by decide:2≠0),min_eq_right zero_le_one,mul_zero,sub_zero]
    exact unit_int _ _ (fun _=>(Complex.norm_exp_ofReal_mul_I _).le)
  obtain ⟨sn,su⟩:=slack_range rn ru
  apply contraction_bound _ bp sn su dp
  intro r br hr
  refine (eq r).2.trans ?_
  exact (add_le_add_right (dispersion sc fm dp cr lo hi r br hr)
    (cushion ρ)).trans_eq (by unfold slack; ring)

end OrdinaryWildThreeHalves.EvenFit.Signed
end
