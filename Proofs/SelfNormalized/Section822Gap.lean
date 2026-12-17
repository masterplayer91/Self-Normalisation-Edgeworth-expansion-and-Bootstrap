import SelfNormalized.Section822Density
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {α:Type*} [MeasurableSpace α] {w f H:α→ℝ} {Q:ProbabilityMeasure α}
def slack (ρ:ℝ):=ρ+cushion ρ
theorem slack_range (rn:0≤ρ) (ru:ρ<1): 0≤slack ρ ∧ slack ρ<1 := by
  unfold slack cushion;constructor <;>linarith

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
