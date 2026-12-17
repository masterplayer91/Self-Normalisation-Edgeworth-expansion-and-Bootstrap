import SelfNormalized.Section840SignedLaplace
import SelfNormalized.Section840CoreStrip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open One.Refit (contour)
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


open Section811 Calibration.Base
open WildOrthantGeometry (orthant gaussianOrthantMass)
theorem moving_int [NeZero n] (P:ProbabilityMeasure (Vec p)) (hm:Measurable h)
    (st:Strip n J h θ s H T B c) :
    Integrable (fun x:Rows n p=>|(retainAll n J h H T).indicator (fun _=>1:Rows n p→ℝ) x| *
      ∏j,exp (θ j*movingEvent J s h x j)) (sample P n):=by
  have fl:cap (guard J h H T) (signedZ n 1 (contour θ 0) J)
      (shift n (contour θ 0) s (logSize n p) J h) c :=by
    intro x good;rw [phase_real];exact st.upper 1 (by norm_num) x good
  have i:Integrable (movingWave J s h H T (contour θ 0)) (sample P n):=by
    have m:=movingEvent_meas n J s hm
    have me:=retain_meas n J hm H T
    have mi:Measurable (movingWave (n:=n) J s h H T (contour θ 0)):=by
      unfold movingWave
      exact (Complex.measurable_ofReal.comp (measurable_const.indicator me)).mul (by fun_prop)
    refine (integrable_const ((exp c)^n)).mono' mi.aestronglyMeasurable (ae_of_all _ fun x=>?_ )
    rw [moving_tensor,tensor,norm_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s:=univ) (fun _ _=>norm_nonneg _) (fun (i:Fin n) _=>fw_le fl (x i))
  refine i.norm.congr (ae_of_all _ fun z=>?_ )
  simp [movingWave,norm_mul,contour,Complex.norm_exp,Complex.re_sum,
    Complex.mul_re,Real.exp_sum]

theorem moving_transform [NeZero n] (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p)
    (h:Vec p→ℝ) (s H T:ℝ) (θ t:Vec k) :
    (∫x:Rows n p,((((retainAll n J h H T).indicator (fun _=>1:Rows n p→ℝ) x):ℝ):ℂ)*
      Complex.exp (∑j,contour θ t j*(movingEvent J s h x j:ℂ)) ∂sample P n)=
    (valAt P n θ t J s h H T 1)^n:=by
  change (∫x,movingWave J s h H T (contour θ t) x ∂sample P n)=_
  simp_rw [moving_tensor];rw [tensor_mean];rfl
#print axioms moving_int
end OrdinaryWildThreeHalves.EvenFit.Signed
