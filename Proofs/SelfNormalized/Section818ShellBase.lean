import OrdinaryWildThreeHalves
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
set_option maxHeartbeats 1400000

def shellBill (k : ℕ) : ℝ := (1+(k:ℝ)^2)*exp (-(k:ℝ))

theorem shellBill_summable : Summable shellBill := by
  have p := Real.summable_pow_mul_exp_neg_nat_mul 2 (show 0 < (1:ℝ) by norm_num)
  unfold shellBill
  simpa only [shellBill,add_mul,one_mul,neg_mul] using Real.summable_exp_neg_nat.add p

def shellK : ℝ := 4 * ∑' k, shellBill k

theorem shellK_nonneg : 0 ≤ shellK :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by unfold shellBill; positivity)

theorem shell_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (parts : ℕ → Set Ω) {D : ℝ} (dn : 0 ≤ D)
    (fee : ∀ k, μ.real (parts k) ≤ 4*D*shellBill k) (sub : E ⊆ ⋃ k, parts k) :
    μ.real E ≤ shellK * D := by
  have sm := shellBill_summable.mul_left (4*D)
  have nn (k) : 0 ≤ 4*D*shellBill k := by unfold shellBill; positivity
  have b : μ E ≤ ENNReal.ofReal (shellK*D) := by
    calc _ ≤ μ (⋃ k,parts k) := measure_mono sub
         _ ≤ ∑' k,μ (parts k) := measure_iUnion_le _
         _ ≤ ∑' k,ENNReal.ofReal (4*D*shellBill k) := by
            apply ENNReal.tsum_le_tsum
            intro k
            exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
              (ENNReal.ofReal_le_ofReal (fee k))
         _ = _ := by
            rw [←ENNReal.ofReal_tsum_of_nonneg nn sm,tsum_mul_left,shellK]
            congr 1
            ring
  simpa only [ENNReal.toReal_ofReal (mul_nonneg shellK_nonneg dn)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top b

theorem shell_tilt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → ℝ) (b : ℝ) (E : Set Ω) (em : MeasurableSet E)
    (ib : Integrable (fun x=>exp (h x)) μ) (lo : ∀ x∈E,b≤h x) :
    μ.real E ≤ (∫ x,exp (h x) ∂μ)*exp (-b)*(μ.tilted h).real E := by
  let Z:=∫ x,exp (h x) ∂μ
  have zp:0<Z:=integral_exp_pos ib
  let Q:=μ.tilted h
  have q:Q.real E=(∫ x in E,exp (h x) ∂μ)/Z:=by
    dsimp only [Q,Measure.real]
    rw [tilted_apply_eq_ofReal_integral' _ em,integral_div,ENNReal.toReal_ofReal (by positivity)]
  have p:=integral_mono_ae (μ:=μ.restrict E) (integrable_const (exp b)) ib.integrableOn
    ((ae_restrict_mem em).mono (fun x hx=>exp_le_exp.mpr (lo x hx)))
  rw [setIntegral_const,smul_eq_mul] at p
  change _≤Z*exp (-b)*Q.real E
  rw [q,Real.exp_neg]
  calc μ.real E ≤ (∫x in E,exp (h x) ∂μ)/exp b := (le_div_iff₀ (exp_pos _)).mpr p
       _ = _ := by field_simp;ring

theorem shell_gap {x y t σ r : ℝ} (tn : 0 ≤ t) (sp : 0 < σ)
    (rh : t^2+1/σ ≤ r) (raw : t*√(1+y) ≤ x) (lin : x-t/2*y ≤ t)
    (sqn : 0 ≤ 1+y) (k : ℕ) (lo : (k:ℝ) ≤ |y|/σ) (hi : |y|/σ < k+1) :
    t^2+k ≤ t*x + r*|y| ∧ |x-t/2*y-t| ≤ (1+t)*(1+(k:ℝ)^2)*σ^2 := by
  let s := √(1+y)
  have sp0 : 0 ≤ s := sqrt_nonneg _
  have ss : s^2 = 1+y := sq_sqrt sqn
  have ds : |s-1| ≤ |y| := by
    apply le_trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ s+1))
    rw [←abs_of_nonneg (by linarith : 0 ≤ s+1),←abs_mul,show (s-1)*(s+1)=y by nlinarith]
  have ds2 := pow_le_pow_left₀ (abs_nonneg _) ds 2
  rw [sq_abs,sq_abs] at ds2
  have sx : t*s ≤ x := raw
  constructor
  · have sm : 1 ≤ s+|y| := by linarith only [(abs_le.mp ds).1]
    have rt := mul_le_mul_of_nonneg_right rh (abs_nonneg y)
    have tx := mul_le_mul_of_nonneg_left sx tn
    have ts := mul_le_mul_of_nonneg_left sm (sq_nonneg t)
    rw [add_mul,one_div,inv_mul_eq_div] at rt
    linarith only [rt,tx,ts,lo]
  · have y2 := pow_le_pow_left₀ (abs_nonneg y) ((div_lt_iff₀ sp).mp hi).le 2
    rw [sq_abs,mul_pow] at y2
    have sy : (s-1)^2 ≤ 2*(1+(k:ℝ)^2)*σ^2 :=
      ds2.trans (y2.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg ((k:ℝ)-1)]) (sq_nonneg _)))
    rw [abs_of_nonpos (by linarith only [lin] : x-t/2*y-t ≤ 0)]
    have sy' := mul_le_mul_of_nonneg_left sy tn
    have e := congrArg (fun z=>t*z) ss
    change t*s^2=t*(1+y) at e
    linarith only [e,sy',sx,mul_nonneg (by positivity : 0 ≤ 1+(k:ℝ)^2) (sq_nonneg σ)]

end OrdinaryWildThreeHalves.EvenFit.Scatter
