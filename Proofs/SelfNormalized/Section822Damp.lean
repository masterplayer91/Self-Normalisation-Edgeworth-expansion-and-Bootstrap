import SelfNormalized.Section822Variation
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

theorem transform (P:ProbabilityMeasure (Vec p)) (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s:ℝ)
    (h:Vec p→ℝ) (θ t:Vec k) (H T:ℝ) :
    let D:=logSize n p
    let f:=fun x=> projection J (linear n ε t) (quadPart n s t) x + (coef n p t/n)*h x
    factor P n (contour θ t) s D J h H T (signedZ n ε (contour θ t) J) =
      Complex.exp (imag ((∑j,t j)/(n:ℝ)*(s/2))) *
        (∫x,oscillate (tilt n ε J s D h θ H T) f 1 x ∂(P:Measure (Vec p))) := by
  intro D f
  unfold factor mean
  rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x
  dsimp only [fw,oscillate,tilt]
  by_cases good:x∈guard J h H T
  · rw [Set.indicator_of_mem good,Set.indicator_of_mem good,phase_eq,
      Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
    congr 1
    rw [show incline n ε J s D h t x = (∑j,t j)/(n:ℝ)*(s/2)+f x by
      unfold incline f coef D; ring]
    simp only [imag,Complex.ofReal_add,one_mul]
    ring
  · rw [Set.indicator_of_not_mem good,Set.indicator_of_not_mem good]
    simp

theorem damp (data:dataClass P M κ U) (sc:Score P h L) (he:ε^2=1)
    (w:Scale (contour θ 0) s (logSize n p) V) (hn:0≤H) (tn:0≤T) (bn:0≤B)
    (bh:1≤B*H^4) (bt:1≤B*T^2)
    (hc:∀x∈guard J h H T,incline n ε J s (logSize n p) h θ x≤c)
    (cr:projectedGap P m b ρ) (kp:0<k) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (small:variation c (2*V/√n) B * Motion.price k L M ≤ (1-ρ)/8)
    (t:Vec k) (ok:freqBand n L b (slack ρ) (coef n p t) t) :
    let D:=logSize n p
    ‖factor P n (contour θ t) s D J h H T (signedZ n ε (contour θ t) J)‖ ≤
      (∫x,tilt n ε J s D h θ H T x ∂(P:Measure (Vec p))) *
        (1-Motion.contraction b (slack ρ)*min 1 (energy t/n)) := by
  intro D
  have he':|ε|=1:=by rw [←sqrt_sq_eq_abs,he,sqrt_one]
  have a:=(tilt_variation data sc he' w hn tn bn bh bt hc).trans small
  let u:=linear n ε t
  let v:=quadPart n s t
  let f:=projection J u v
  have fm:Measurable f:=by unfold f projection;fun_prop
  have uv:energy u=energy t/n:=energy_linear n he t
  have hcr(r:ℝ) (hr:b≤|r| *√(energy t/n)): ‖chf ((P:Measure (Vec p)).map f) r‖≤ρ:=
    project_chf cr J kp km u v r (by rwa [uv]) bp
  have e:=weighted_gap (tilt_meas n ε J s D sc.meas θ H T) (tilt_nn n ε J s D h θ H T)
    (tilt_int sc.meas hc) bp rn ru a sc fm (sqrt_nonneg _) hcr ok.1 ok.2
  rw [sq_sqrt (div_nonneg (e_non t) (Nat.cast_nonneg _))] at e
  unfold D
  rw [transform,norm_mul,imag_unit,one_mul]
  exact e

end OrdinaryWildThreeHalves.EvenFit.Signed
