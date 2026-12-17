import SelfNormalized.Section822Phase
import SelfNormalized.Section822Gap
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

variable {θ:Vec k} {ε s H T c B V:ℝ} {J:Fin k ↪ Fin p}

theorem exp_weight {c u r:ℝ} (cap:u≤c) (rn:0≤r) (dom:|u|≤r+r^2):
    |exp u-1|≤(2*(1+exp c))*r := by
  by_cases sm:r≤1
  · have h:=complex_exp_segment_bound (u:ℂ) 0
    rw [Complex.exp_zero,←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re,Complex.zero_re,Real.exp_zero,
      sub_zero,Complex.norm_real,Real.norm_eq_abs] at h
    have t:max (exp u) 1 ≤ 1+exp c :=
      max_le (by linarith [exp_le_exp.mpr cap]) (le_add_of_nonneg_right (exp_nonneg _))
    exact h.trans ((mul_le_mul t (show |u|≤2*r by nlinarith) (abs_nonneg _) (by positivity)).trans_eq
      (by ring))
  · have e:=le_of_not_ge sm
    have z:|exp u-1|≤1+exp c:=abs_le.mpr
      ⟨by linarith [exp_pos u,exp_pos c],by linarith [exp_le_exp.mpr cap]⟩
    exact z.trans ((show 1+exp c ≤ 2*(1+exp c) by linarith [exp_pos c]).trans
      (le_mul_of_one_le_right (by positivity) e))

theorem tilt_int (hm:Measurable h) (cap:∀x∈guard J h H T,incline n ε J s D h θ x≤c) :
    Integrable (tilt n ε J s D h θ H T) (P:Measure (Vec p)) := by
  refine (integrable_const (exp c)).mono' (tilt_meas n ε J s D hm θ H T).aestronglyMeasurable
    (ae_of_all _ fun x=>?_ )
  rw [Real.norm_eq_abs,abs_of_nonneg (tilt_nn ..)]
  unfold tilt
  by_cases good:x∈guard J h H T
  · rw [Set.indicator_of_mem good];exact exp_le_exp.mpr (cap x good)
  · rw [Set.indicator_of_not_mem good];exact exp_nonneg _

def variation (c V B:ℝ) := 2*(1+exp c)*V*64+B

theorem tilt_variation (data:dataClass P M κ U) (sc:Score P h L) (he:|ε|=1)
    (w:Scale (contour θ 0) s D V) (hn:0≤H) (tn:0≤T) (bn:0≤B)
    (bh:1≤B*H^4) (bt:1≤B*T^2)
    (cap:∀x∈guard J h H T,incline n ε J s D h θ x≤c) :
    (∫x,|tilt n ε J s D h θ H T x-1| ∂(P:Measure (Vec p))) ≤
      variation c (2*V/√n) B * Motion.price k L M := by
  have vn:=w.nonneg
  have cr:=wallet_charge sc data J
  have fee0:0≤variation c (2*V/√n) B:=by unfold variation;positivity
  have ti:=tilt_int (P:=P) sc.meas cap
  refine le_trans ?_ (cr.mul fee0).est
  refine integral_mono (f:=fun x=>|tilt n ε J s D h θ H T x-1|)
    (ti.sub (integrable_const 1)).abs (cr.mul fee0).int (fun x=>?_ )
  change |tilt n ε J s D h θ H T x - 1| ≤ variation c (2*V/√n) B * wallet J h x
  have nn:=cr.nn x
  unfold tilt variation
  rw [add_mul]
  by_cases good:x∈guard J h H T
  · rw [Set.indicator_of_mem good]
    apply le_add_of_le_of_nonneg _ (mul_nonneg bn nn)
    let z:=Z n (contour θ 0) J x
    let d:=shift n (contour θ 0) s D J h x
    have one:|incline n ε J s D h θ x|≤radius z d + radius z d^2:=by
      rw [←phase_real n ε J s D h θ 0 x]
      refine (Complex.abs_re_le_norm _).trans ((norm_sub_le ..).trans ?_)
      rw [signedZ,norm_mul,Complex.norm_real,Real.norm_eq_abs,he,one_mul]
      exact add_le_add (le_add_of_nonneg_right (sqrt_nonneg _)) ((le_add_of_nonneg_left
        (sq_nonneg ‖z‖)).trans (rsq z d))
    have m:= (pow_le_pow_right₀ (mass_ge J h x) (by decide:1≤4)).trans (mass_bound J h x)
    rw [pow_one] at m
    refine (exp_weight (cap x good) (rnon z d) one).trans ?_
    refine (mul_le_mul_of_nonneg_left ((scaled_radius w n J h x).trans
      (mul_le_mul_of_nonneg_left m (by positivity))) (by positivity)).trans_eq ?_
    ring
  · rw [Set.indicator_of_not_mem good,zero_sub,abs_neg,abs_one]
    exact le_add_of_nonneg_of_le (by positivity) (guard_price J hn tn bn bh bt x good)

end OrdinaryWildThreeHalves.EvenFit.Signed
