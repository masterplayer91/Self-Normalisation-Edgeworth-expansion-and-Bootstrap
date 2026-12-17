import SelfNormalized.Section828Moving
import SelfNormalized.Section828Envelope
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


variable {Mol:NumSpace p→ℝ} [NeZero n]

theorem faceTrial_meas (hn:0≤H)
    (sa:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a))):
    Measurable (faceTrial w χ d₀ a):=by
  obtain ⟨_,_,wt⟩:=anchored_weight zero_lt_one hn sa
  have osc:Continuous (fun v:Rows n p × RankPlane p=>rawOsc v.2 v.1):=by
    unfold rawOsc planePair point rawFeature
    fun_prop
  have m:Measurable (fun v:Rows n p × RankPlane p=>anchored w χ d₀ a v.2 * rawOsc v.2 v.1):=
    (wt.1.comp measurable_snd).mul osc.measurable
  have mi:Measurable (fun x:Rows n p=>∫z,anchored w χ d₀ a z * rawOsc z x):=
    m.stronglyMeasurable.integral_prod_right'.measurable
  exact Complex.continuous_re.measurable.comp mi

theorem trialDerivative_meas (hn:0≤H)
    (sa:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (sb:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ (a+1/(n:ℝ))))):
    Measurable (trialDerivative w χ d₀ a):=
  measurable_const.mul ((faceTrial_meas hn sb).sub (faceTrial_meas hn sa))

theorem trialDerivative_nonneg [NeZero p]
    (cor:Correlation (correl P) κ U) (kp:0<κ) (up:0<U)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (hd:d₀∉badScatter P n D) (cut:∀v,2*D<‖v‖ → χ v=0)
    (q:KernelLaw n T w Mol) (clip:∀v,χ v∈Icc (0:ℝ) 1) (hn:0≤H)
    (lo:a∈Icc η (1-η)) (hi:a+1/(n:ℝ)∈Icc η (1-η))
    (sa:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ a)))
    (sb:SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ (a+1/(n:ℝ)))))
    (x:Rows n p):0≤trialDerivative w χ d₀ a x:=by
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  let z:=point x+center d₀
  have sh:z.2=shift d₀ x:=by simp [z,center,shift,sub_eq_add_neg]
  rw [trialDerivative,face_eq hn sa,face_eq hn sb]
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  rw [trial,trial,box_identity q,box_identity q]
  by_cases e:2*D<‖z.2‖
  · rw [cut z.2 e,zero_mul,zero_mul]
  have bound:‖z.2‖≤3*D:=by linarith only [not_lt.mp e,dp]
  have u:chartWidth d₀ a z.2 ≤ chartWidth d₀ (a+1/(n:ℝ)) z.2:=by
    intro j
    have l:=(cor.local_width kp up dp ds sm ep lo near bound j 1).2.2.2.1
    have r:=(cor.local_width kp up dp ds sm ep hi near bound j 1).2.2.2.1
    rw [l,r,sh]
    exact exact_mono x d₀ (ep.trans_le lo.1) (le_add_of_nonneg_right (by positivity))
      (by linarith [hi.2]) j
  refine mul_le_mul_of_nonneg_left ?_ (clip _).1
  exact setIntegral_mono_set (q.shift _).1.integrableOn (ae_of_all _ fun _=>q.nn _)
    (ae_of_all _ fun _ hx=>Icc_subset_Icc (neg_le_neg u) u hx)

#print axioms trialDerivative_meas
#print axioms trialDerivative_nonneg
end SelfNormalized.TwoRunBounds.Pop
end
