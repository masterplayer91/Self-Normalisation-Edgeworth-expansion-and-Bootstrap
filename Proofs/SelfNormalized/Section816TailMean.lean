import SelfNormalized.Section816TailDesign
import SelfNormalized.Section814Marked
import SelfNormalized.Section815ShiftPrice
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Tail
variable {n p:ℕ}
set_option maxHeartbeats 1600000

theorem marked_price (P:ProbabilityMeasure (Vec p)) (j:Fin p) {M₆ τ:ℝ}
    (pos:0<τ) (fi:Integrable (fun y:Vec p=>(y j)^6) (P:Measure (Vec p)))
    (moment:(∫y,(y j)^6 ∂(P:Measure (Vec p)))≤M₆) :
    (sample P n).real {x|marked x τ j} ≤ n * (M₆/τ^6) := by
  let E : Set (Vec p) := {y| τ^6 < (y j)^6}
  have em : MeasurableSet E := measurableSet_lt measurable_const ((measurable_pi_apply j).pow_const _)
  have tail : (P:Measure (Vec p)).real E ≤ M₆/τ^6 :=
    (Section813.markov_gen _ _ (fun x=>by positivity) fi (pow_pos pos 6)).trans
      (div_le_div_of_nonneg_right moment (by positivity))
  let D := fun i:Fin n => (fun x:Rows n p => x i) ⁻¹' E
  have sub : {x:Rows n p | marked x τ j} ⊆ ⋃ i,D i := by
    rintro x ⟨i,hi⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    change τ^6 < (x i j)^6
    have u := pow_lt_pow_left₀ hi pos.le (by decide : 6 ≠ 0)
    simpa only [Even.pow_abs (by decide : Even 6)] using u
  have each(i) : (sample P n).real (D i) ≤ M₆/τ^6 :=
    ((sample_row_preserving P i).measureReal_preimage em.nullMeasurableSet).le.trans tail
  apply ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le D)).trans
  simpa using sum_le_sum (s:=Finset.univ) fun i _ => each i

theorem weighted_price (P:ProbabilityMeasure (Vec p)) (j:Fin p) {M₆ τ L:ℝ}
    (pos:0<τ) (fi:Integrable (fun y:Vec p=>(y j)^6) (P:Measure (Vec p)))
    (moment:(∫y,(y j)^6 ∂(P:Measure (Vec p)))≤M₆)
    (g:Vec p→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤L):
    let Z:=∫y,exp (g y) ∂(P:Measure (Vec p))
    (∫x in {x|marked x τ j}, exp (∑i,g (x i)) ∂sample P n)≤
        Z^n*(n*(exp (2*L)*M₆/τ^6)):=by
  intro Z
  let Q:=rowTilt P g gm cap
  have m: (∫y,(y j)^6 ∂(Q:Measure (Vec p)))≤exp (2*L)*M₆:=
    (tilted_expectation_bound P gm cap fi (fun y=>by positivity)).trans (mul_le_mul_of_nonneg_left moment (exp_nonneg _))
  have del:=marked_price (n:=n) Q j pos (integrable_row_tilt P gm cap fi) m
  let T:=fun x:Rows n p=>∑i,g (x i)
  have law:(sample P n).tilted T=sample Q n:=sample_tilt_eq P g gm cap n
  have eq:(∫x,exp (T x) ∂sample P n)=Z^n:=by
    dsimp only [T];simp_rw [Real.exp_sum]
    let ms:∀_:Fin n,MeasureSpace (Vec p):=fun _=>⟨(P:Measure (Vec p))⟩
    have h:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>Vec p)
      (fun _ y=>exp (g y)) ms (fun _=>inferInstanceAs (SigmaFinite (P:Measure (Vec p))))
    change (∫x,∏i,exp (g (x i)) ∂sample P n)=∏_:Fin n,Z at h
    simpa only [prod_const,card_univ,Fintype.card_fin] using h
  have zi:Integrable (fun y=>exp (g y)) (P:Measure (Vec p)):=int_bdd _ gm.exp (fun y=>by
    rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap _)))
  have zp:0<Z^n:=pow_pos (integral_exp_pos zi) _
  have qq:(sample Q n).real ({x|marked x τ j})=(∫x in {x|marked x τ j},exp (T x) ∂sample P n)/Z^n:=by
    rw [←law,Measure.real,tilted_apply_eq_ofReal_integral,eq,integral_div,ENNReal.toReal_ofReal]
    positivity
  rw [qq] at del
  have q:=(div_le_iff₀ zp).mp del
  exact q.trans_eq (mul_comm _ _)

/-- Marked contribution of the deterministic second-stage envelope,
integrated over the original parent sample. -/
theorem envelope_integral (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    {M M₆ τ L H B C s:ℝ} (pos:0<τ) (hp:0<H) (bn:0≤B) (cn:0≤C) (sn:0≤s)
    (fi:Integrable (fun y:Vec p=>(y j)^6) (P:Measure (Vec p)))
    (moment:(∫y,(y j)^6 ∂(P:Measure (Vec p)))≤M₆)
    (fi₄:Integrable (fun y:Vec p=>(y j)^4) (P:Measure (Vec p)))
    (four:(∫y,(y j)^4 ∂(P:Measure (Vec p)))≤M)
    (budget:max 2 (coeff B (cost C s n)*(1+H^3))≤L):
    let a:=coeff B (cost C s n)
    let z:=exp ((n:ℝ)*exp L*(2*M/H^4+a*(2+M)))
    (∫x in {x|marked x τ j}, envelope B C s H x j ∂sample P n) ≤
      (2*(1+C)*exp (-(s^2)/2)/(1+s)) * (z * (n*(exp (2*L)*M₆/τ^6))) := by
  intro a z
  have an:0≤a := by unfold a coeff cost; positivity
  have f := weighted_price (n:=n) P j pos fi moment (fun x=>millsRow a H (x j))
    ((millsRow_measurable _ _).comp (measurable_pi_apply _))
    (fun x=>(millsRow_bounded an hp.le _).2.trans budget)
  have mm : 0 ≤ M₆ := (integral_nonneg (μ:=(P:Measure (Vec p))) (fun y=>show 0≤y j ^ 6 by positivity)).trans moment
  unfold envelope
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact f.trans (mul_le_mul_of_nonneg_right (millsRow_normalizer P j fi₄ four an hp budget n) (by positivity))
end OrdinaryWildThreeHalves.Section811.Tail
