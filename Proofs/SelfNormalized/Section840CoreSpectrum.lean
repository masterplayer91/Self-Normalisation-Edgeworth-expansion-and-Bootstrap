import SelfNormalized.Section840CoreStrip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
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
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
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
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

def peak (P:ProbabilityMeasure (Vec p)) (θ:Vec k) (J:Fin k→Fin p) :=
  bil (pop J P) θ θ /2 + 1

theorem real_magnitude [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (he:ε^2=1)
    (w:Scale (contour θ 0) s (logSize n p) V)
    (small:tax n V B c (Motion.price k L M)≤1/n) :
    (∫x,tilt n ε J s (logSize n p) h θ H T x ∂(P:Measure (Vec p))) ≤ exp (peak P θ J/n) := by
  let f:=valAt P n θ 0 J s h H T
  let A:=1+base P n (contour θ 0) J
  obtain ⟨e,o⟩:=val_bounds data sc st 0 w
  have t:‖f ε-A‖ ≤ 1/(n:ℝ) := by
    rcases sq_eq_one_iff.mp he with a|a
    · rw [a,show f 1 - A=even (f 1) (f (-1))-A+odd (f 1) (f (-1)) by
         unfold even odd;ring]
      exact (norm_add_le ..).trans ((add_le_add e o).trans small)
    · rw [a,show f (-1) - A=even (f 1) (f (-1))-A-odd (f 1) (f (-1)) by
         unfold even odd;ring]
      exact (norm_sub_le ..).trans ((add_le_add e o).trans small)
  have q:= (Complex.re_le_norm _).trans t
  unfold f A at q
  rw [val_real,base_zero,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.one_re] at q
  apply le_trans _ (add_one_le_exp _)
  unfold peak;rw [add_div];linarith

theorem magnitude [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (he:ε^2=1)
    (w:Scale (contour θ 0) s (logSize n p) V)
    (small:tax n V B c (Motion.price k L M)≤1/n) (t:Vec k) :
    ‖valAt P n θ t J s h H T ε‖ ≤ exp (peak P θ J/n) := by
  let D:=logSize n p
  have i:=tilt_int (P:=P) sc.meas (st.upper ε he)
  unfold valAt factor mean
  refine (norm_integral_le_of_norm_le i ?_).trans (real_magnitude data sc st he w small)
  filter_upwards with x
  unfold fw tilt
  by_cases good:x∈guard J h H T
  · rw [Set.indicator_of_mem good,Set.indicator_of_mem good,Complex.norm_exp,phase_real]
  · rw [Set.indicator_of_not_mem good,Set.indicator_of_not_mem good,norm_zero]

end OrdinaryWildThreeHalves.EvenFit.Signed
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

def screen (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ t:Vec k) (J:Fin k→Fin p) (a:ℝ) :=
  exp (peak P θ J / n - a*min 1 (energy t/n))

theorem screen_lower (data:dataClass P M κ U) (kn:0≤κ) (J:Fin k↪Fin p)
    (n:ℕ) (θ t:Vec k) (au:a≤1) :
    1 ≤ screen P n θ t J a * exp 1 := by
  have q:= (mul_nonneg kn (e_non θ)).trans (population_block_spectrum P data J θ).1
  have pp:0≤peak P θ J/n:=div_nonneg (by unfold peak;positivity) (Nat.cast_nonneg _)
  have h:0≤min 1 (energy t/n):=le_min zero_le_one (div_nonneg (e_non t) (Nat.cast_nonneg _))
  rw [screen,←exp_add]
  exact Real.one_le_exp (by linarith [mul_le_of_le_one_left h au,min_le_left (1:ℝ) (energy t/n)])

theorem screen_base (data:dataClass P M κ U) (J:Fin k↪Fin p)
    (n:ℕ) (θ t:Vec k) (an:0≤a) (ak:a≤κ/2) :
    ‖Complex.exp (base P n (contour θ t) J)‖ ≤ screen P n θ t J a := by
  rw [Complex.norm_exp,base_real,screen,exp_le_exp,peak]
  have q:κ*energy t ≤ bil (pop J P) t t :=(population_block_spectrum P data J t).1
  have f: a * energy t ≤ bil (pop J P) t t/2:= by
    linarith only [mul_le_mul_of_nonneg_right ak (e_non t),q]
  have g:=mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (energy t/n)) an
  rw [←mul_div_assoc] at g
  rw [sub_div,add_div]
  linarith only [g,div_le_div_of_nonneg_right f (Nat.cast_nonneg n),
    show (0:ℝ)≤1/n by positivity]

theorem screened [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (room:Room n p k θ s V B c L M ρ)
    (cr:projectedGap P m b ρ) (kp:0<k) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (t:Vec k) (ok:freqBand n L b (slack ρ) (coef n p t) t)
    (ac:a≤Motion.contraction b (slack ρ)) (he:ε^2=1) :
    ‖valAt P n θ t J s h H T ε‖ ≤ screen P n θ t J a := by
  have q:=damp data sc he room.real st.hn st.tn st.bn st.bh st.bt
    (st.upper ε he) cr kp km bp rn ru room.tv t ok
  have mn:=le_min zero_le_one (div_nonneg (e_non t) (Nat.cast_nonneg n))
  have v:1-Motion.contraction b (slack ρ)*min 1 (energy t/n) ≤
      exp (-(a*min 1 (energy t/n))) := by
    refine le_trans ?_ (add_one_le_exp _);linarith [mul_le_mul_of_nonneg_right ac mn]
  refine q.trans ?_
  rw [screen,Real.exp_sub,div_eq_mul_inv _ (exp _),←Real.exp_neg]
  have mnn:0≤∫x,tilt n ε J s (logSize n p) h θ H T x ∂(P:Measure (Vec p)):=integral_nonneg (fun x=>tilt_nn ..)
  exact (mul_le_mul_of_nonneg_left v mnn).trans
    (mul_le_mul_of_nonneg_right (real_magnitude data sc st he room.real room.mgf) (exp_nonneg _))

end OrdinaryWildThreeHalves.EvenFit.Signed
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

theorem screen_pow [NeZero n] (P:ProbabilityMeasure (Vec p)) (θ t:Vec k) (J:Fin k→Fin p) (a:ℝ) :
    screen P n θ t J a^n = exp (peak P θ J)*exp (-(a*min (n:ℝ) (energy t))) := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e:min 1 (energy t/n)=min (n:ℝ) (energy t)/n:=by
    rw [←min_div_div_right np.le,div_self np.ne']
  rw [screen,←exp_nat_mul,e,←exp_add]
  congr 1;field_simp;ring

theorem base_pow [NeZero n] (P:ProbabilityMeasure (Vec p)) (a:Fin k→ℂ) (J:Fin k→Fin p) :
    Complex.exp (base P n a J)^n = Complex.exp (quad a 0 (pop J P)) := by
  have nn:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [base_as,←Complex.exp_nat_mul,mul_div_cancel₀ _ nn]

end OrdinaryWildThreeHalves.EvenFit.Signed
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {K B E c R u:ℝ}
variable [NeZero n] [NeZero p]

theorem grow (kn:0≤K) (en:0≤E) (rn:0≤R) (c:ℝ) (uu:1≤u) :
    leading c (K*u) E R ≤ leading c K E R*u^6 := by
  have un:=zero_le_one.trans uu
  have cn:=cost_nn c
  have t(i:ℕ):fare c (K*u) E R i ≤ fare c K E R i * u^i := by
    have f:=mul_le_mul_of_nonneg_left (le_mul_of_one_le_right en (one_le_pow₀ uu (n:=i)))
      (mul_nonneg cn rn)
    unfold fare
    rw [←mul_assoc (2:ℝ) K u,mul_pow (2*K)]
    linarith only [f]
  have q:=pow_le_pow_left₀ (fare_nn c (mul_nonneg kn un) en rn 3) (t 3) 2
  have e:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ uu (by decide:4≤6))
    (add_nonneg (fare_nn c kn en rn 4) (show 0≤16*K^4 by positivity))
  unfold leading
  linarith only [mul_le_mul_of_nonneg_left e (exp_nonneg 1),
    mul_le_mul_of_nonneg_left (t 4) (exp_nonneg 1),
    mul_le_mul_of_nonneg_left q (sq_nonneg (exp 1))]

theorem scale_freq {s D:ℝ} {θ:Vec k} (ku:(k:ℝ)≤K)
    (w:Scale (contour θ 0) s D K) (t:Vec k) :
    Scale (contour θ t) s D (2*K*(1+energy t)) := by
  have ep:=e_non t
  have kn:=w.nonneg
  have l:K≤2*K*(1+energy t):=by nlinarith
  refine ⟨?_,w.level.trans l,w.score.trans l⟩
  have eq(j:Fin k): contour θ t j = contour θ 0 j + imag (t j) :=by simp [contour,imag]
  have ex(j:Fin k):|t j| ≤ 1+energy t:=by
    have a:t j^2≤energy t:=single_le_sum (f:=fun j=>t j^2) (fun i _=>sq_nonneg _) (mem_univ j)
    nlinarith [sq_abs (t j),sq_nonneg (|t j|-1/2)]
  refine (sum_le_sum fun j _=>show ‖contour θ t j‖≤‖contour θ 0 j‖+(1+energy t) by
    rw [eq];exact (norm_add_le ..).trans (add_le_add_left ((imag_norm _).le.trans (ex j)) _)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith only [w.wave,mul_le_mul_of_nonneg_right ku (show 0≤1+energy t by positivity),
    mul_nonneg kn ep]

end OrdinaryWildThreeHalves.EvenFit.Signed
end
