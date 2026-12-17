import SelfNormalized.Section817FitTotal

/-! Both sides of a central threshold. A single deterministic reference
controls the fitted errors at any number of sample-dependent arguments. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 470000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildOrthantGeometry (gaussianOrthantMass gaussian_orthant_log_cost
  gaussian_orthant_shift_log gaussianMass_pos_one)

def fitShift (κ U : ℝ) := 1/κ/2 + |log (√(π/((1/U)/2)))| + 2*(1/κ)

theorem fit_shift_mass (H : Matrix (Fin k) (Fin k) ℝ) (kp : 0 < κ) (up : 0 < U)
    (lo : ∀ z, (1/U)*energy z ≤ bil H z z) (hi : ∀ z,bil H z z ≤ (1/κ)*energy z)
    {s t : ℝ} (hs : |t-s| * (1+|s|) ≤ 1) :
    gaussianOrthantMass H (flatCut t) ≤
      exp (fitShift κ U)^k * gaussianOrthantMass H (flatCut s) := by
  let V := 1+|s|
  let q := 1/(2*V^2)
  let L := log (√(π/((1/U)/2)))
  let h := flatCut (k:=k) (t-s)
  have v1 : 1 ≤ V := le_add_of_nonneg_right (abs_nonneg _)
  have v2 : 1 ≤ V^2 := one_le_pow₀ v1
  have vp : 0 < V := by linarith
  have qp : 0 < q := by unfold q; positivity
  have qu : q ≤ 1/2 := by unfold q; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have c := gaussian_orthant_log_cost H (T:=|s|) (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le)
    lo hi (flatCut s) (fun _ => le_rfl)
  have b := gaussian_orthant_shift_log H (one_div_pos.mpr up) lo (flatCut s) h qp qu c
  rw [show flatCut s + h = flatCut t by funext i; unfold h flatCut; dsimp;ring] at b
  have l1 : 2*q*((k:ℝ)*((1/κ)*V^2/2+L)) ≤ k*(1/κ/2+|L|) := by
    rw [show 2*q*((k:ℝ)*((1/κ)*V^2/2+L)) = k*(1/κ/2+L/V^2) by
      unfold q;field_simp;ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_left ((div_le_iff₀ (by positivity)).mpr
      ((le_abs_self L).trans (le_mul_of_one_le_right (abs_nonneg _) v2))) _) (by positivity)
  have l2 : bil H h h/q ≤ (k:ℝ)*(2*(1/κ)) := by
    refine (div_le_div_of_nonneg_right (hi h) qp.le).trans ?_
    have e : energy h = k*(t-s)^2 := by simp [energy,h,flatCut]
    have d := pow_le_pow_left₀ (by positivity) hs 2
    rw [mul_pow,sq_abs,one_pow] at d
    rw [e,show (1/κ)*((k:ℝ)*(t-s)^2)/q = (k:ℝ)*(2*(1/κ))*((t-s)^2*V^2) by
      unfold q;field_simp;ring]
    exact mul_le_of_le_one_right (by positivity) d
  have r := (abs_le.mp b).2.trans (add_le_add l1 l2)
  have x := (gaussianMass_pos_one H (one_div_pos.mpr up) lo (flatCut t)).1
  have y := (gaussianMass_pos_one H (one_div_pos.mpr up) lo (flatCut s)).1
  apply (Real.log_le_log_iff x (mul_pos (pow_pos (exp_pos _) _) y)).mp
  rw [log_mul (by positivity) y.ne', log_pow, log_exp]
  unfold fitShift
  unfold L at r
  linarith only [r]

theorem fit_shift_width {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (kp : 0 < κ) (up : 0 < U) (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t z : ℝ} (zn : 0 ≤ z) (hs : |t-s| * (1+|s|) ≤ 1) (V : ℝ) :
    allWidth n P A t z V x ≤ allWidth n P A s (z*exp (fitShift κ U)) V x := by
  apply sum_le_sum
  intro J _
  apply mul_le_mul_of_nonneg_right _ (width_nn ..)
  apply avg_le
  intro o
  let Q := law o P
  let F := factor o A
  let j : Fin J.card ↪ Fin p := (J.orderEmbOfFin rfl).toEmbedding
  let H : Matrix (Fin J.card) (Fin J.card) ℝ := (blockPopulation Q j)⁻¹
  have sp := population_block_inverse_spectrum Q (rotated o P data) kp up j
  have e := fit_shift_mass H kp up (fun z => (sp.2.2.2 z).1) (fun z => (sp.2.2.2 z).2) hs
  have gm : upperIntersection F J t ≤ exp (fitShift κ U)^J.card*upperIntersection F J s := by
    rw [population_intersection_precision Q (rotated o P data) kp up F (factor_ok o fac),
      population_intersection_precision Q (rotated o P data) kp up F (factor_ok o fac)]
    exact e
  refine (mul_le_mul_of_nonneg_left gm (by positivity : 0 ≤ (2*z)^J.card)).trans_eq ?_
  unfold F; simp only [mul_pow]; ring

open SelfNormalized.WildCube (Parameters Data curve)

theorem fit_window_crossing {η β u γ b : ℝ}
    (h : Parameters ν B η β M κ U u γ) (bp : 0 < b) (bu : b ≤ 1/8)
    (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * rate n p^2 ∧
    ∀ x ∉ E, ∀ t : ℝ, (|min s t-s| * (1+|s|) ≤ 1) → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      fitFull ν P A B L b (min s t) t x < FineStrip.boundary s x := by
  have w := h.weights
  have wt : weightClass ν B := ⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn : 0 ≤ B := by
    obtain ⟨x,hx⟩ := w.2.1.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨d,dp,g⟩ := gap_of_density w.1
  obtain ⟨R,S,δ,rp,sp,tp,_,ex⟩ := band_exception (M:=M) (K:=U) h.lower bp (by linarith : b ≤ 1) bn (le_refl 0)
  let a := fitDecay d κ
  let z := fitZ L a κ U
  let V := 6*(B+1)*L
  have ap : 0 < a := fit_decay_pos dp h.lower
  have zn : 0 ≤ z := zero_le_one.trans (fitZ_pos ..)
  obtain ⟨F,fp,cc⟩ := cost_all h (by positivity : 0 ≤ (2*z)*exp (fitShift κ U)) V
  let Y := 2*fitNoiseConst a κ*exp 1
  have yn : 0 ≤ Y := by have := fit_noise_const_nn a κ; unfold Y; positivity
  obtain ⟨F',fp',ff⟩ := lost_strip h.freq_pos h.gap_lo h.gap_hi h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt bp bu yn
  let m := (12 : ℝ)
  let a₁ := (26*m)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₂ := (4*L^2)*4*(retFreqScale R B)^2 * uniformOrderConstant
  have p1 : 0 < a₁+1 := by unfold a₁ m uniformOrderConstant; positivity
  have p2 : 0 < a₂+1 := by unfold a₂ uniformOrderConstant; positivity
  let ε := min (min δ 1) (min (a/(a₁+1)) (1/(a₂+1)))
  have ep : 0 < ε := lt_min (lt_min tp zero_lt_one) (lt_min (div_pos ap p1) (one_div_pos.mpr p2))
  refine ⟨S+F+F'+1/ε^2,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  by_cases sm : rate n p ≤ ε
  · obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
        rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
      simpa only [ε, le_min_iff] using sm
    have rn : 0 ≤ rate n p := by have hh := logSize_ge_one n p;rw [rate_sqrt_form];positivity
    have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
    have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
    let E := originalLinearBandBad (n:=n) (p:=p) M κ B b R 0
    let Z : Set (Rows n p) := {x | FineStrip.boundary s x ≤ allWidth n P A s ((2*z)*exp (fitShift κ U)) V x}
    have e := (measureReal_union_le (μ:=sample P n) E Z).trans
      (add_le_add (ex n p P (Move.design data) su) (cc n p P A data fac s central))
    let Z' : Set (Rows n p) := {x | FineStrip.boundary s x ≤ Y*(fraction b x+rate n p^2)}
    have e' := (measureReal_union_le (μ:=sample P n) (E∪Z) Z').trans
      (add_le_add e (ff n p P A (Move.design data) (single_gap zero_lt_one data) fac s central))
    rw [←add_mul,←add_mul] at e'
    refine ⟨(E∪Z)∪Z',e'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) (sq_nonneg _)),?_⟩
    intro x hx t st hH sh eH
    have q := fit_full_bound (Move.design data) wt bn h.lower (h.lower.trans_le h.ordered)
      dp g A fac x rp (le_refl m) (b:=b) (fun he => hx (Or.inl (Or.inl he)))
      ru h₁ h₂ (min_le_right s t) hH sh eH
    have qw : allWidth n P A s ((2*z)*exp (fitShift κ U)) V x < FineStrip.boundary s x :=
      not_le.mp (fun i => hx (Or.inl (Or.inr i)))
    have qn : Y*(fraction b x+rate n p^2) < FineStrip.boundary s x :=
      not_le.mp (fun i => hx (Or.inr i))
    have f : 0 ≤ fraction b x := by unfold fraction; positivity
    have qy := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left f) yn).trans_lt qn
    have shift := fit_shift_width (Move.design data) h.lower (h.lower.trans_le h.ordered)
      A fac x (by positivity : 0 ≤ 2*z) st V
    have r := q.trans_lt (add_lt_add (shift.trans_lt qw) qy)
    linarith only [r]
  · refine ⟨Set.univ,?_,fun x hx => False.elim (hx (Set.mem_univ x))⟩
    rw [measureReal_univ_eq_one]
    have e := pow_le_pow_left₀ ep.le (le_of_not_ge sm) 2
    have f : 1 ≤ 1/ε^2*rate n p^2 := by
      rw [one_div,inv_mul_eq_div];exact (one_le_div (by positivity)).mpr e
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

end OrdinaryWildThreeHalves.EvenFit
end
