import SelfNormalized.Section817FitSigned

/-! Uniform second-moment price for removing the comparison noise.
The Hermite degree is at most two regardless of the number of columns. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811

structure FitL2 (f : Vec p → ℝ) (b : ℝ) : Prop where
  mem : MemLp f 2 (fitStd p)
  bound : (∫ w, f w ^ 2 ∂fitStd p) ≤ b

theorem FitL2.intg {f : Vec p → ℝ} {b : ℝ} (h : FitL2 f b) :
    Integrable (fun w => f w ^ 2) (fitStd p) :=
  (memLp_two_iff_integrable_sq h.mem.aestronglyMeasurable).mp h.mem

theorem FitL2.mono {f : Vec p → ℝ} {b d : ℝ} (h : FitL2 f b) (u : b ≤ d) :
    FitL2 f d := ⟨h.mem,h.bound.trans u⟩

theorem FitL2.smul {f : Vec p → ℝ} {b : ℝ} (h : FitL2 f b) (x : ℝ) :
    FitL2 (fun w => x*f w) (x^2*b) := by
  refine ⟨h.mem.const_mul x, ?_⟩
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

theorem FitL2.add {f g : Vec p → ℝ} {b d : ℝ} (h : FitL2 f b) (u : FitL2 g d) :
    FitL2 (fun w => f w + g w) (2*(b+d)) := by
  refine ⟨h.mem.add u.mem,?_⟩
  have i := (h.intg.add u.intg).const_mul 2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i ?_).trans ?_
  · filter_upwards with w
    simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (f w-g w)]
  · simp only [Pi.add_apply,integral_const_mul, integral_add h.intg u.intg]
    linarith [h.bound,u.bound]

theorem FitL2.sum {f : Fin k → Vec p → ℝ} {b : Fin k → ℝ}
    (h : ∀ i, FitL2 (f i) (b i)) :
    FitL2 (fun w => ∑ i,f i w) (k*∑ i,b i) := by
  refine ⟨memLp_finset_sum _ (fun i _ => (h i).mem),?_⟩
  have i := (integrable_finset_sum univ fun j _ => (h j).intg).const_mul (k:ℝ)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i
    (ae_of_all _ fun w => sum_sq (fun j => f j w))).trans ?_
  rw [integral_const_mul, integral_finset_sum _ (fun j _ => (h j).intg)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (h j).bound) (by positivity)

def fitH := 1 + ∫ y, 10*(1+y^6) ∂(gaussianReal 0 1)
theorem fitH_lower : 1 ≤ fitH := le_add_of_nonneg_right (integral_nonneg (fun _ => by positivity))

theorem fit_he_sq (r : ℕ) : (∫ y, he r y ^ 2 ∂(gaussianReal 0 1)) ≤ fitH^r := by
  by_cases e : r = 0
  · simp [he,e]
  have b := integral_mono_of_nonneg
    (ae_of_all (gaussianReal 0 1) fun y => sq_nonneg (he r y))
    (gauss_poly6_integrable.const_mul 10) (ae_of_all _ fun y => he_sq_le r y)
  refine b.trans ((show _ ≤ fitH from le_add_of_nonneg_left zero_le_one).trans ?_)
  simpa only [pow_one] using pow_le_pow_right₀ fitH_lower (Nat.one_le_iff_ne_zero.mpr e)

theorem fit_hermite_l2 (m : Fin p → ℕ) (md : (∑ i,m i) ≤ 2) :
    FitL2 (fitHerm m) (fitH^2) := by
  refine ⟨fit_hermite_mem m,?_⟩
  let ms : ∀ _ : Fin p, MeasureSpace ℝ := fun _ => ⟨gaussianReal 0 1⟩
  let sf : ∀ i, @SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume :=
    fun _ => inferInstanceAs (SigmaFinite (gaussianReal 0 1))
  let f := fun (i : Fin p) (x : ℝ) => he (m i) x ^ 2
  simp only [fitHerm,←Finset.prod_pow]
  refine le_trans (@integral_fintype_prod_eq_prod ℝ _ (Fin p) _ (fun _ => ℝ) f ms sf).le ?_
  change (∏ i,∫ y,he (m i) y^2 ∂(gaussianReal 0 1)) ≤ _
  refine (prod_le_prod (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i _ => fit_he_sq (m i))).trans ?_
  rw [prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ fitH_lower md

theorem fit_linear_l2 (u : Vec p) :
    FitL2 (fitLinear u) (p*energy u*fitH^2) := by
  have h (i : Fin p) := (fit_hermite_l2 (fitIndex i) (by simp [fitIndex])).smul (u i)
  exact (FitL2.sum h).mono (by rw [←sum_mul,←mul_assoc];exact le_rfl)

theorem fit_quadratic_l2 (u v : Vec p) :
    FitL2 (fitQuadratic u v) ((p:ℝ)^2*energy u*energy v*fitH^2) := by
  have h (i j : Fin p) := (fit_hermite_l2 (fitIndex i+fitIndex j)
    (by simp [fitIndex,sum_add_distrib])).smul (u i*v j)
  apply (FitL2.sum (fun i => FitL2.sum (h i))).mono
  simp only [mul_pow,←sum_mul,←mul_sum,energy]
  ring_nf; exact le_rfl


theorem fit_dual_energy {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (kp : 0 < κ) (up : 0 < U) (A : Fin k → Vec p) (J : Fin k ↪ Fin p)
    (fac : ∀ j l,(∑ i,A j i*A l i) = pop J P j l) (j : Fin k) :
    energy (fitDual P J A j) ≤ 1/κ := by
  let R := blockPopulation P J
  let F := R⁻¹
  let D := fitDual P J A
  have sp := population_block_inverse_spectrum P data kp up J
  have dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0 :=
    fit_dual A R F fac sp.2.1
  have e : energy (D j) = F j j := by
    change (∑ i, (D j i)^2) = _
    have ee (i) : D j i ^ 2 = ∑ l, F j l * (D j i * A l i) := by
      rw [sq]
      conv_lhs => rhs; change ∑ l, F j l * A l i
      rw [mul_sum]
      apply sum_congr rfl
      intro l _; ring
    simp_rw [ee]
    rw [sum_comm]
    simp [←mul_sum,dual,mul_ite]
  rw [e]
  have h := (sp.2.2.2 (fitAxis j 1)).2
  simpa [energy,fitAxis,bil,ite_mul,mul_ite,ite_pow] using h

def fitNormBase (κ : ℝ) := √(2 + 4*((1/κ)^2*fitH^2 + (1/κ)*fitH^2))

theorem fit_signed_l2 [NeZero p] {D : Fin k → Vec p} {Δ : Table k}
    {t : ℝ} (kp : 0 < κ) (du : ∀ j,energy (D j) ≤ 1/κ)
    (c1 : ∀ j l, |Δ j l| ≤ 1) (c2 : ∀ j, |t| * |Δ j j| ≤ 1) (ks : k ≤ p) :
    FitL2 (fitSigned D Δ t) ((fitNormBase κ * (p:ℝ)^3)^2) := by
  let a := (p:ℝ)^2 * (1/κ)^2 * fitH^2
  let b := (p:ℝ) * (1/κ) * fitH^2
  have an : 0 ≤ a := by unfold a;positivity
  have bn : 0 ≤ b := by unfold b;positivity
  have s1 (j l : Fin k) : FitL2 (fun w => Δ j l/2*fitQuadratic (D j) (D l) w) a := by
    apply ((fit_quadratic_l2 (D j) (D l)).smul (Δ j l/2)).mono
    have x : (Δ j l/2)^2 ≤ 1 := by
      have := (abs_le.mp (c1 j l))
      nlinarith [this.1,this.2]
    refine (mul_le_of_le_one_left (by have := e_non (D j);have := e_non (D l);positivity) x).trans ?_
    unfold a
    rw [sq (1/κ),←mul_assoc ((p:ℝ)^2)]
    have := e_non (D l)
    gcongr <;> apply du
  have s2 (j : Fin k) : FitL2 (fun w => -t*Δ j j/2 * fitLinear (D j) w) b := by
    apply ((fit_linear_l2 (D j)).smul (-t*Δ j j/2)).mono
    have x : (-t*Δ j j/2)^2 ≤ 1 := by
      have := c2 j
      rw [←abs_mul,abs_le] at this
      nlinarith [this.1,this.2]
    refine (mul_le_of_le_one_left (by have := e_non (D j);positivity) x).trans ?_
    unfold b; gcongr; apply du
  have s0 : FitL2 (fun _ : Vec p => 1) 1 := ⟨memLp_const _,by simp⟩
  refine (s0.add ((FitL2.sum (fun j => FitL2.sum (s1 j))).add (FitL2.sum s2))).mono ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hk : (k:ℝ) ≤ (p:ℝ) := by exact_mod_cast ks
  calc
    _ ≤ 2*(1+2*(p*(p*(p*(p*a)))+p*(p*b))) := by gcongr
    _ = 2+4*((p:ℝ)^6*((1/κ)^2*fitH^2)+(p:ℝ)^3*((1/κ)*fitH^2)) := by unfold a b; ring
    _ ≤ 2*(p:ℝ)^6+4*((p:ℝ)^6*((1/κ)^2*fitH^2)+(p:ℝ)^6*((1/κ)*fitH^2)) := by
      gcongr
      · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ p1)
      all_goals first | exact p1 | norm_num | assumption
    _ = _ := by
      unfold fitNormBase
      rw [mul_pow,sq_sqrt (by positivity)]
      ring

theorem fit_signed_norm [NeZero p] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (kp : 0 < κ) (up : 0 < U) (A : Fin k → Vec p) (J : Fin k ↪ Fin p)
    (fac : ∀ j l,(∑ i,A j i*A l i) = pop J P j l) (x : Rows n p) {t V : ℝ}
    (v1 : 1 ≤ V) (tv : |t| ≤ V)
    (sm : width V (pop J P) J x ≤ 1/16) :
    fitSignedNorm P A J x t ≤ fitNormBase κ * (p:ℝ)^3 := by
  let Δ := raw J x - pop J P
  have hp := fourth_nn k V
  have bp := block_nn J x
  have fn : 0 ≤ fourthCoef k V/n*blockFourth J x := by positivity
  have tn := total_nn Δ
  have an := e_non (av J x)
  have e := mul_nonneg (sq_nonneg V) an
  have f := mul_nonneg (show 0 ≤ V^4 by positivity) tn
  unfold width at sm
  have vs : V^4 * total Δ ≤ 1 := by unfold Δ at *;linarith only [sm,tn,fn,e]
  have tl : total Δ ≤ 1 := (le_mul_of_one_le_left tn (one_le_pow₀ v1)).trans vs
  have h1 (j l) := (entry Δ j l).trans ((sqrt_le_sqrt tl).trans_eq sqrt_one)
  have h2 (j) : |t| * |Δ j j| ≤ 1 := by
    refine (mul_le_mul tv (entry Δ j j) (abs_nonneg _) (by positivity)).trans ?_
    apply (sq_le_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,sq_sqrt tn,one_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ v1 (by decide : 2 ≤ 4)) tn).trans vs
  have h := fit_signed_l2 kp (fit_dual_energy data kp up A J fac) h1 h2
    (by simpa using Fintype.card_le_of_injective _ J.injective)
  exact Real.sqrt_le_iff.mpr ⟨by unfold fitNormBase; positivity,h.bound⟩

end OrdinaryWildThreeHalves.EvenFit
end
