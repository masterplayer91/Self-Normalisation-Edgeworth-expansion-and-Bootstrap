import SixthParentTransfer
import PrepivotQuarticWindows
open MeasureTheory Set Real Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents EmpiricalReservoir EmpiricalMoments OrdinaryCLT
open EmpiricalFrequency EmpiricalTube EmpiricalTwoBands TrueBoundedComponent PolynomialBandShift
private theorem truncated_phase_class {p:ℕ} [NeZero p] (P:RowLaw p) {q M u κ K:ℝ} (hq:2≤q)
    (std:standardRows P) (mom:momentBound P q M) (spec:spectralBounds P κ K)
    (hu:0<u) (budget:1+(p:ℝ)*M≤u^q) :
    let B:=1+(p:ℝ)*M
    let e:=3*B*u^(2-q)
    ∃ Q:RowLaw p,
      (∫x:Vec p,x ∂(Q:Measure (Vec p)))=0 ∧ (∀ᵐ x ∂(Q:Measure (Vec p)),‖x‖≤u) ∧
      momentBound Q q (M+3*B) ∧ spectralBounds Q (κ-p*e) (K+p*e) ∧
      (∀i j,|correl Q i j-correl P i j|≤e) ∧
      (∀f:Vec p→ℂ,Measurable f→(∀x,‖f x‖≤1)→‖(∫x,f x ∂(Q:Measure (Vec p)))-(∫x,f x ∂(P:Measure (Vec p)))‖≤4*(B/u^q)) ∧
      (∀ (n:ℕ) [NeZero n] (j:Method) {η a:ℝ}, 0<η → η≤1/2 → a∈Icc η (1-η) →
        |coverage P (rule (n:=n) j η) a-coverage Q (rule (n:=n) j η) a|≤2*(n:ℝ)*(B/u^q)) := by
  intro B e
  obtain ⟨Q,mean,supp,cov,phase,cmp⟩:=common_bounded_parent P (by linarith) std mom hu budget
  have pos:0≤q:=by linarith
  have bound (x:Vec p) (i:Fin p): |x i|≤‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  have entries(i j):|correl Q i j-correl P i j|≤e:=by
    apply cmp 2 (by norm_num) hq (fun x=>x i*x j) (by fun_prop)
    intro x;rw [abs_mul,Real.rpow_two,pow_two];exact mul_le_mul (bound x i) (bound x j) (abs_nonneg _) (norm_nonneg _)
  refine ⟨Q,mean,supp,?_,spectral_perturb P Q spec entries,entries,phase,cov⟩
  · intro i
    have m:Measurable (fun x:Vec p=>|x i|^q):=(measurable_pi_apply i).abs.pow_const q
    have d (x:Vec p):abs (|x i|^q)≤‖x‖^q:= by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)];exact Real.rpow_le_rpow (abs_nonneg _) (bound x i) pos
    have hi:Integrable (fun x:Vec p=>|x i|^q) (Q:Measure (Vec p)):=by
      apply (integrable_const (μ:=(Q:Measure (Vec p))) (u^q)).mono' m.aestronglyMeasurable
      filter_upwards [supp] with x hx
      exact (d x).trans (Real.rpow_le_rpow (norm_nonneg _) hx pos)
    have err:=cmp q (by linarith) le_rfl _ m d
    rw [sub_self,Real.rpow_zero,mul_one] at err
    exact ⟨hi,by dsimp [B];linarith [le_abs_self ((∫x:Vec p,|x i|^q ∂(Q:Measure (Vec p)))-(∫x:Vec p,|x i|^q ∂(P:Measure (Vec p)))),(mom i).2]⟩

private theorem scaleBand {p k d:ℕ}(F:Frame p k d):
    ∃U:ℝ,1≤U ∧ ∀(Q:RowLaw p)(a:Vec p),(∀j,1/2≤a j ∧ a j≤2)→
      ∀{b R ρ:ℝ}, localBand F Q b R ρ → localBand F (scaleLaw a Q) (U*b) (R/U) ρ:=by
  obtain ⟨U,up,dist⟩:=distort_units F
  refine ⟨U,up,?_⟩
  intro Q a good b R ρ gap t ht
  have u0:0<U:=by linarith
  have m:=dist a good t
  have bs:b≤‖unitFreq F a t‖:=(mul_le_mul_left u0).mp (ht.1.trans m.2)
  have bt:‖unitFreq F a t‖≤R:=m.1.trans (by have h:‖t‖*U≤R:=(le_div_iff₀ u0).mp ht.2;linarith only [h])
  have v:=gap _ ⟨bs,bt⟩
  change ‖∫x,phase F t x ∂(Q:Measure (Vec p)).map (units a)‖≤ρ
  rw [integral_map (units_measurable a).aemeasurable (phase_meas F t).aestronglyMeasurable]
  apply (le_of_eq (congrArg norm (integral_congr_ae (ae_of_all _ (fun y=>?_))))).trans v
  unfold phase liftedPhase
  congr 3
  apply sum_congr rfl;intro j _
  rw [feature_units];dsimp only [unitFreq];ring

/-- An arbitrarily prescribed cap ε√n with constants uniform in the random
sixth-moment price. On the complementary branch the required C(1+pM)/n²
already exceeds one. Every coverage rule uses the original full sample. -/
theorem small_cap_sixth_window {p k d:ℕ}[NeZero p](F:Frame p k d){κ K ε:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<ε){ρ:ℝ}(r1:ρ<1):
    ∃c U C k' K':ℝ,0<c ∧ 1≤U ∧ 0<C ∧ 0<k' ∧ 0<K' ∧
     ∀(n:ℕ)[NeZero n](P:RowLaw p){M b R:ℝ},0≤M→standardRows P→momentBound P 6 M→spectralBounds P κ K→
      localBand F P b R ρ →
      1≤C*(1+p*M)/(n:ℝ)^2 ∨
      ∃Q:RowLaw p, standardRows Q ∧ momentBound Q 6 (c*(1+p*M)) ∧ spectralBounds Q k' K' ∧
        (∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤ε*sqrt n) ∧ localBand F Q (U*b) (R/U) ((1+ρ)/2) ∧
        (∀(j:Method){η a:ℝ},0<η→η≤1/2→a∈Icc η (1-η)→
          |coverage P (rule (n:=n) j η) a-coverage Q (rule (n:=n) j η) a|≤C*(1+p*M)/(n:ℝ)^2):=by
  let k₀:=κ/2;let K₀:=K+κ/2
  let l:=(sqrt K₀)⁻¹;let L:=(sqrt k₀)⁻¹
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have p1:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have k₀p:0<k₀:=half_pos kp;have K₀p:0<K₀:=add_pos Kp (half_pos kp)
  have lp:0<l:=inv_pos.mpr (sqrt_pos.mpr K₀p)
  have Lp:0<L:=inv_pos.mpr (sqrt_pos.mpr k₀p)
  let θ:=ε/L
  have tp:0<θ:=div_pos ep Lp
  have gr:0<1-ρ:=sub_pos.mpr r1
  let A:=min (θ^6) (min (min κ 1*θ^4/(6*p)) ((1-ρ)*θ^6/8))
  have positive:0<A:=lt_min (by positivity) (lt_min (div_pos (mul_pos (lt_min kp zero_lt_one) (pow_pos tp 4)) (by positivity)) (by positivity))
  let C:=max A⁻¹ (2/θ^6)
  have cp:0<C:=(inv_pos.mpr positive).trans_le (le_max_left ..)
  obtain ⟨U,up,scale⟩:=scaleBand F
  refine ⟨4*L^6,U,C,k₀*l^2,K₀*L^2,by positivity,up,cp,by positivity,by positivity,?_⟩
  intro n _ P M b R mp st mom sp gap
  let B:=1+(p:ℝ)*M
  have bp:0<B:=by dsimp only [B];positivity
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have n1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  by_cases big:A*(n:ℝ)^2≤B
  · left;rw [le_div_iff₀ (sq_pos_of_pos np)]
    calc (1:ℝ)*n^2=A⁻¹*(A*n^2):=by field_simp
         _ ≤ A⁻¹*B:=mul_le_mul_of_nonneg_left big (inv_nonneg.mpr positive.le)
         _ ≤ C*B:=mul_le_mul_of_nonneg_right (le_max_left ..) bp.le
  right
  let u:=θ*sqrt (n:ℝ)
  have u0:0<u:=mul_pos tp (sqrt_pos.mpr np)
  have six:u^(6:ℝ)=θ^6*(n:ℝ)^3:=by
    rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast];dsimp only [u];rw [mul_pow,show 6=2*3 by decide,pow_mul (sqrt _) 2 3,sq_sqrt np.le]
  have m4:u^((2:ℝ)-6)=(θ^4*(n:ℝ)^2)⁻¹:=by
    rw [show (2:ℝ)-6= -((4:ℕ):ℝ) by norm_num,rpow_neg u0.le,rpow_natCast];dsimp only [u]
    rw [mul_pow,show 4=2*2 by decide,pow_mul (sqrt _) 2 2,sq_sqrt np.le]
  have small:B≤A*(n:ℝ)^2:=le_of_lt (lt_of_not_ge big)
  have nn:(n:ℝ)^2≤(n:ℝ)^3:=by nlinarith only [mul_le_mul_of_nonneg_right n1 (sq_nonneg (n:ℝ))]
  have budget:B≤u^(6:ℝ):=by rw [six];exact small.trans (mul_le_mul (min_le_left ..) nn (sq_nonneg _) (pow_nonneg tp.le _))
  have bv:B≤(min κ 1*θ^4/(6*p))*(n:ℝ)^2:=small.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_left ..)) (sq_nonneg _))
  have bv':B≤((1-ρ)*θ^6/8)*(n:ℝ)^3:=small.trans (mul_le_mul ((min_le_right ..).trans (min_le_right ..)) nn (sq_nonneg _) (by positivity))
  obtain ⟨Q,mean,supp,mom₀,sp₀,entries,phaseComp,cover⟩:=truncated_phase_class P (by norm_num: (2:ℝ)≤6) st mom sp u0 budget
  let e:=3*B*u^((2:ℝ)-6)
  have ke:(p:ℝ)*e≤min κ 1/2:=by
    dsimp only [e];rw [m4,←mul_assoc,←div_eq_mul_inv,le_div_iff₀ (by positivity:0<(2:ℝ)),div_mul_eq_mul_div,div_le_iff₀ (by positivity:0<θ^4*(n:ℝ)^2)]
    have q:=mul_le_mul_of_nonneg_right bv (show 0≤6*(p:ℝ) by positivity)
    field_simp [pp.ne'] at q
    nlinarith only [q]
  have ek:(p:ℝ)*e≤κ/2:=ke.trans (by linarith only [min_le_left κ (1:ℝ)])
  have e0:0≤e:=by dsimp only [e];positivity
  have e1:e≤1/2:=(le_mul_of_one_le_left e0 p1).trans (ke.trans (by linarith only [min_le_right κ (1:ℝ)]))
  have specQ:spectralBounds Q k₀ K₀:=by
    intro z;have v:=sp₀ z;have s0:0≤∑i,z i^2:=sum_nonneg (fun _ _=>sq_nonneg _)
    exact ⟨(mul_le_mul_of_nonneg_right (show k₀≤κ-p*e by dsimp only [k₀];linarith only [ek]) s0).trans v.1,
     v.2.trans (mul_le_mul_of_nonneg_right (show K+p*e≤K₀ by dsimp only [K₀];linarith only [ek]) s0)⟩
  let a:=fun i=>(sqrt (correl Q i i))⁻¹
  obtain ⟨bounds,st₂,mo₂,sp₂,cap₂,_⟩:=normalize_bounded_parent Q (q:=6) k₀p K₀p (by decide) u0.le mean supp mom₀ specQ
  have unitsGood(i):1/2≤a i ∧ a i≤2:=by
    have sq:=entries i i
    rw [(st i).2] at sq
    change |correl Q i i - 1| ≤ e at sq
    have rootLo : 1/2≤sqrt (correl Q i i):=by
      apply le_sqrt_of_sq_le;nlinarith only [(abs_le.mp sq).1,e1]
    have rootHi : sqrt (correl Q i i)≤2:=by
      apply (sqrt_le_left (by norm_num)).2;nlinarith only [(abs_le.mp sq).2,e1]
    have rp:0<sqrt (correl Q i i):=by linarith
    dsimp only [a];rw [inv_eq_one_div,le_div_iff₀ rp,div_le_iff₀ rp];constructor <;>linarith
  refine ⟨scaleLaw a Q,st₂,?_,sp₂,?_,scale Q a unitsGood ?_,?_⟩
  · intro i;refine ⟨(mo₂ i).1,(mo₂ i).2.trans ?_⟩
    have mb:M≤B:=by dsimp only [B];nlinarith only [le_mul_of_one_le_left mp p1]
    dsimp only [B] at mb ⊢
    nlinarith only [mul_le_mul_of_nonneg_left mb (pow_nonneg Lp.le 6)]
  · convert cap₂ using 3
    dsimp only [L,θ,u];field_simp;ring
  · intro t ht
    have v:=phaseComp (phase F t) (phase_meas F t) (fun x=>(unitPhase F t x).le)
    have base:=gap t ht
    have h:=norm_add_le ((∫x,phase F t x ∂(Q:Measure (Vec p)))-(∫x,phase F t x ∂(P:Measure (Vec p)))) (∫x,phase F t x ∂(P:Measure (Vec p)))
    rw [sub_add_cancel] at h
    have cost:4*(B/u^(6:ℝ))≤(1-ρ)/2:=by
      rw [six,←mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [bv']
    exact h.trans (by linarith only [v,base,cost])
  · intro j η a0 ep el ha
    rw [positive_scale_coverage Q a (fun i=>lp.trans_le (bounds i).1) j ep el ha]
    have hv:=cover n j ep el ha
    apply hv.trans
    change 2*n*(B/u^(6:ℝ))≤C*B/(n:ℝ)^2
    rw [six]
    calc 2*n*(B/(θ^6*(n:ℝ)^3))=(2/θ^6)*B/(n:ℝ)^2:=by field_simp;ring
         _ ≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) bp.le) (sq_nonneg _)
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.small_cap_sixth_window
