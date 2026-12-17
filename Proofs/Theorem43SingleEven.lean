import Theorem43SingleStrips

/-!
# Paired tangent transforms for the ordinary single wild bootstrap

The observations enter both statistics. The bootstrap centers each column
before multiplying the rows. The observed statistic uses the raw rows. No simulation or sample
splitting is part of the procedure. The groups of rows in the estimates
serve only to prove bounds on probabilities.

* two_widths is the conditional expansion in an imaginary frequency ball.
  The first variation is an explicit linear function of the raw Gram error.
* first_variation bounds the signed contribution of that term against an
  observed paired tangent transform on the very same data.
* mixed_fourier combines these estimates at order D³/n for fixed blocks.
* uniform_damping applies at arbitrary imaginary frequencies on a shifted
  contour. It uses the density of the multiplier on active rows.
* total_estimate sums widths over Gaussian intersections under the sampling
  law and crossing tilts. The constants are independent of n and p.
* peak_crossing combines the retained tilted estimates with a central strip.
* all_subsets gives the corresponding unnormalized Fourier estimate on the
  imaginary axis over all coordinate subsets, including the discarded ones.
* all_pairs sums the signed dependence estimate over all pairs of blocks
  with Gaussian intersection weights and a dimension-independent constant.

The equalities are for tangent transforms. Converting these estimates into
a uniform coverage error for the nonlinear maximum at its own fitted left
quantile still requires additional estimates. The proposition Theorem43Single
from the original project remains a target, not an input to these proofs.
-/

/-! ## 1. Sign reversal in the numerator and the quadratic denominator -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

/-- The sign-paired Taylor error is fourth order. The quadratic
    perturbation is the same at both signs. -/
def radius (z d : ℂ) : ℝ := ‖z‖ + √‖d‖
def core (z d : ℂ) : ℂ := z^2/2-d
def G (z d : ℂ) : ℂ := Complex.exp (core z d)

theorem rnon (z d : ℂ) : 0 ≤ radius z d := by unfold radius; positivity

theorem rsq (z d : ℂ) : ‖z‖^2 + ‖d‖ ≤ radius z d ^ 2 := by
  unfold radius
  nlinarith [Real.sq_sqrt (norm_nonneg d), mul_nonneg (norm_nonneg z) (Real.sqrt_nonneg ‖d‖)]

theorem core_le (z d : ℂ) : ‖core z d‖ ≤ radius z d ^ 2 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_div,norm_pow];norm_num
  nlinarith [rsq z d]

theorem small_cubic {z d:ℂ} (h:radius z d ≤ 1) :
    ‖Complex.exp (z-d)-(1+(z-d)+(z-d)^2/2+(z-d)^3/6)‖ ≤
    exp 1 * radius z d ^ 4 := by
  have ds:‖d‖≤√‖d‖:=by
    have a:√‖d‖≤1:= (le_add_of_nonneg_left (norm_nonneg z)).trans h
    nlinarith [Real.sq_sqrt (norm_nonneg d),Real.sqrt_nonneg ‖d‖]
  have sm:‖z-d‖≤radius z d:=(norm_sub_le ..).trans (add_le_add_left ds _)
  have t:=Complex.norm_exp_sub_sum_le_norm_mul_exp (z-d) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at t
  refine t.trans ?_
  rw [mul_comm]
  exact mul_le_mul (exp_le_exp.mpr (sm.trans h))
    (pow_le_pow_left₀ (norm_nonneg _) sm _) (by positivity) (exp_nonneg _)

theorem small_avg {z d:ℂ} (h:radius z d ≤ 1) :
    ‖(Complex.exp (z-d)+Complex.exp (-z-d))/2-(1+core z d)‖ ≤
    (exp 1 + 3)*radius z d ^ 4 := by
  let r:=radius z d
  let f:=fun v:ℂ=>1+(v-d)+(v-d)^2/2+(v-d)^3/6
  have rn:=rnon z d
  have dn:‖d‖≤r^2:=by linarith [rsq z d,sq_nonneg ‖z‖]
  have d1:‖d‖≤1:=dn.trans (pow_le_one₀ rn h)
  have d2:‖d‖^2≤r^4:=by simpa [←pow_mul] using pow_le_pow_left₀ (norm_nonneg _) dn 2
  have d3:‖d‖^3≤r^4:=(pow_le_pow_of_le_one (norm_nonneg _) d1 (by decide:2≤3)).trans d2
  have zd:‖z‖^2*‖d‖≤r^4:=by
    have a:‖z‖^2 ≤ r^2 := by linarith [rsq z d,norm_nonneg d]
    exact (mul_le_mul a dn (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have rem:‖d^2/2-z^2*d/2-d^3/6‖≤3*r^4:=by
    refine (norm_sub_le ..).trans ((add_le_add_right (norm_sub_le ..) _).trans ?_)
    rw [norm_div,norm_div,norm_div,norm_mul,norm_pow,norm_pow,norm_pow]
    norm_num; linarith only [d2,d3,zd,pow_nonneg rn 4]
  have em:=small_cubic (z:=-z) (d:=d) (by simpa [radius] using h)
  rw [show radius (-z) d=radius z d by simp [radius]] at em
  rw [show (Complex.exp (z-d)+Complex.exp (-z-d))/2-(1+core z d) =
    ((Complex.exp (z-d)-f z)+(Complex.exp (-z-d)-f (-z)))/2+(d^2/2-z^2*d/2-d^3/6) by
    dsimp [f,core];ring]
  refine (norm_add_le ..).trans ((add_le_add (le_refl _) rem).trans ?_)
  rw [norm_div]
  norm_num only [Complex.norm_ofNat]
  have a := (norm_add_le ..).trans (add_le_add (small_cubic h) em)
  exact (add_le_add_right (div_le_div_of_nonneg_right a (by norm_num: (0:ℝ)≤2)) _).trans_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 2. Integrating a single wild multiplier -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {B:ℝ} {ν:ProbabilityMeasure ℝ} {z d:ℂ}

def even (u v:ℂ) := (u+v)/2
def odd (u v:ℂ) := (u-v)/2

theorem even_le {u v:ℂ} {m:ℝ} (hu:‖u‖≤m) (hv:‖v‖≤m) : ‖even u v‖ ≤ m := by
  unfold even; rw [norm_div];norm_num
  linarith [norm_add_le u v]

theorem odd_le {u v:ℂ} {m:ℝ} (hu:‖u‖≤m) (hv:‖v‖≤m) : ‖odd u v‖ ≤ m := by
  unfold odd; rw [norm_div];norm_num
  linarith [norm_sub_le u v]

def phase (z d:ℂ) (w:ℝ) : ℂ := Complex.exp ((w:ℂ)*z-(w:ℂ)^2*d)

theorem scaled (b:ℝ) (bw:|b| ≤ B) (z d:ℂ) :
    radius ((b:ℂ)*z) ((b:ℂ)^2*d) ≤ B*radius z d := by
  unfold radius
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _),←mul_add]
  exact mul_le_mul_of_nonneg_right bw (rnon _ _)

theorem phase_small (w:ℝ) (hw:|w|≤B) (h:B*radius z d ≤ 1) :
    ((w:ℂ)*z-(w:ℂ)^2*d).re ≤ 2 := by
  let a:=(w:ℂ)*z
  let b:=(w:ℂ)^2*d
  have u:radius a b ≤ 1:=(scaled w hw z d).trans h
  have v:=rsq a b
  have l:‖a‖≤radius a b:=le_add_of_nonneg_right (sqrt_nonneg _)
  refine ((Complex.re_le_norm _).trans (norm_sub_le a b)).trans ?_
  linarith [pow_le_one₀ (rnon a b) u (n:=2),sq_nonneg ‖a‖]

theorem iphase (wgt:weightClass ν B) (h:B*radius z d ≤ 1) :
    Integrable (phase z d) (ν:Measure ℝ) := by
  refine (integrable_const (exp 2)).mono'
    (show Continuous (phase z d) by unfold phase;fun_prop).aestronglyMeasurable ?_
  filter_upwards [wgt.2.2] with w hw
  unfold phase
  rw [Complex.norm_exp];exact exp_le_exp.mpr (phase_small w hw h)

theorem mean_quad (wgt:weightClass ν B) (c:ℂ) :
    Integrable (fun w:ℝ=>1+((w^2:ℝ):ℂ)*c) (ν:Measure ℝ) ∧
    (∫w:ℝ,1+((w^2:ℝ):ℂ)*c ∂(ν:Measure ℝ))=1+c := by
  have iw:Integrable (fun w:ℝ=>((w^2:ℝ):ℂ)) (ν:Measure ℝ):=
    (integrable_const (B^2)).mono'
      (show Continuous (fun w:ℝ=>((w^2:ℝ):ℂ)) by fun_prop).aestronglyMeasurable
      (wgt.2.2.mono fun w hw=>by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg w),sq_abs]
          using pow_le_pow_left₀ (abs_nonneg w) hw 2)
  refine ⟨(integrable_const _).add (iw.mul_const _),?_⟩
  rw [integral_add (integrable_const _) (iw.mul_const _),integral_mul_const,
    integral_complex_ofReal]
  simp [wgt.2.1]

theorem even_small (wgt:weightClass ν B) (h:B*radius z d ≤ 1) :
    ‖even (tangentWildFactor ν z d) (tangentWildFactor ν (-z) d) - (1+core z d)‖ ≤
      (exp 1 + 3)*(B*radius z d)^4 := by
  have hn:B*radius (-z) d≤1:=by simpa [radius] using h
  obtain ⟨iq, eq⟩:=mean_quad wgt (core z d)
  have ip:=iphase wgt h
  have im:=iphase wgt hn
  change ‖((∫ w,phase z d w ∂(ν:Measure ℝ))+
      (∫ w,phase (-z) d w ∂(ν:Measure ℝ)))/2-(1+core z d)‖ ≤ _
  rw [←eq,←integral_add ip im,←integral_div]
  erw [←integral_sub ((ip.add im).div_const (2:ℂ)) iq]
  refine (norm_integral_le_of_norm_le_const (C:=(exp 1 + 3)*(B*radius z d)^4) ?_).trans (by simp)
  filter_upwards [wgt.2.2] with w hw
  have sc:=scaled w hw z d
  have t:=small_avg (sc.trans h)
  have ce:core ((w:ℂ)*z) ((w:ℂ)^2*d) = ((w^2:ℝ):ℂ)*core z d:=by
    unfold core;push_cast;ring
  rw [ce,←mul_neg] at t
  exact t.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rnon _ _) sc 4) (by positivity))

theorem odd_small (wgt:weightClass ν B) (h:B*radius z d ≤ 1) :
    ‖odd (tangentWildFactor ν z d) (tangentWildFactor ν (-z) d)‖ ≤
      tangentTaylorConstant 2 * (B * radius z d)^3 := by
  have hn:B*radius (-z) d≤1:=by simpa [radius] using h
  have a := tangent_wild_factor ν wgt z d (fun w hw=>phase_small w hw h)
  have b := tangent_wild_factor ν wgt (-z) d (fun w hw=>phase_small w hw hn)
  rw [neg_sq,norm_neg] at b
  let c:=1+z^2/2-d
  rw [show odd (tangentWildFactor ν z d) (tangentWildFactor ν (-z) d)=
      odd (tangentWildFactor ν z d-c) (tangentWildFactor ν (-z) d-c) by unfold odd;ring]
  exact (odd_le a b).trans_eq (by unfold radius;ring)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 3. Row estimates relative to a common factor bound -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

def K : ℝ := 2 + (exp 1 + 4 + tangentTaylorConstant 2) * exp 1
theorem Kpos : 2 ≤ K := by unfold K tangentTaylorConstant;exact le_add_of_nonneg_right (by positivity)
theorem Kn : 0 ≤ K := by linarith [Kpos]

theorem relative {B:ℝ} {ν:ProbabilityMeasure ℝ} (wgt:weightClass ν B) (bn:0≤B)
    (z d:ℂ) {m:ℝ} (hp:‖tangentWildFactor ν z d‖≤m)
    (hm:‖tangentWildFactor ν (-z) d‖≤m) (hg:‖G z d‖≤m) :
    let r := (B+1)*radius z d
    ‖even (tangentWildFactor ν z d) (tangentWildFactor ν (-z) d) - G z d‖ ≤ m*(K*r^4) ∧
    ‖odd (tangentWildFactor ν z d) (tangentWildFactor ν (-z) d)‖ ≤ m*(K*r^3) := by
  intro r
  have rn:=rnon z d
  have mn:0≤m:=(norm_nonneg _).trans hp
  have rb:B*radius z d ≤ r:=mul_le_mul_of_nonneg_right (by linarith) rn
  have rr:radius z d ≤ r:=le_mul_of_one_le_left rn (by linarith)
  by_cases h:r≤1
  · have s:=rr.trans h
    have c:=core_le z d
    have u:=c.trans (pow_le_one₀ rn s)
    have lower : 1 ≤ m * exp 1 := by
      rw [G,Complex.norm_exp] at hg
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (exp_nonneg _))
      rw [←Real.exp_add]; apply one_le_exp
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans u)).1]
    have aux : 0≤tangentTaylorConstant 2 := by unfold tangentTaylorConstant;positivity
    have lowerK : exp 1 + 4 + tangentTaylorConstant 2 ≤ m*K := by
      have ll:=mul_le_mul_of_nonneg_left lower
        (show 0≤exp 1+4+tangentTaylorConstant 2 by positivity)
      unfold K;nlinarith only [ll,mn]
    constructor
    · have eg:‖G z d-(1+core z d)‖≤r^4:=by
        rw [G,show Complex.exp (core z d)-(1+core z d) =
           Complex.exp (core z d)-1-core z d by ring]
        refine (Complex.norm_exp_sub_one_sub_id_le u).trans ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (c.trans
          (pow_le_pow_left₀ rn rr 2)) 2).trans_eq (by ring)
      rw [norm_sub_rev] at eg
      have a:=(even_small wgt (rb.trans h)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg bn rn) rb 4) (by positivity))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (1+core z d) _).trans ((add_le_add a eg).trans ?_)
      have step:exp 1 + 4 ≤ m*K:=by linarith
      exact le_trans (by ring_nf;exact le_rfl : _ ≤ (exp 1 + 4)*r^4)
        ((mul_le_mul_of_nonneg_right step (by positivity)).trans_eq (by ring))
    · have a:=(odd_small wgt (rb.trans h)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg bn rn) rb 3) aux)
      exact a.trans ((mul_le_mul_of_nonneg_right
        (show tangentTaylorConstant 2 ≤ m*K by linarith [exp_pos (1:ℝ)])
        (pow_nonneg (rn.trans rr) 3)).trans_eq (by ring))
  · have h1:=le_of_not_ge h
    have kj (j:ℕ):2 ≤ K*r^j:=Kpos.trans (le_mul_of_one_le_right Kn (one_le_pow₀ h1))
    constructor
    · exact (norm_sub_le ..).trans ((add_le_add (even_le hp hm) hg).trans
        ((by ring : m+m=m*2).le.trans (mul_le_mul_of_nonneg_left (kj 4) mn)))
    · exact (odd_le hp hm).trans (le_mul_of_one_le_right mn (by linarith [kj 3]))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 4. A simultaneous reversal of every row -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

/-- Bounds propagate through products with a common sign for all rows.
A single sign change is made on the whole design. -/
theorem product_pair {ι:Type*} (S:Finset ι) (u v g:ι→ℂ) (m e o:ι→ℝ)
    (pu:∀i,‖u i‖≤m i) (pv:∀i,‖v i‖≤m i) (pg:∀i,‖g i‖≤m i)
    (eo:∀i,0≤o i) (he:∀i,‖even (u i) (v i)-g i‖≤m i*e i)
    (ho:∀i,‖odd (u i) (v i)‖≤m i*o i):
    ‖odd (∏ i ∈ S,u i) (∏ i ∈ S,v i)‖≤(∏ i ∈ S,m i)*(∑ i ∈ S,o i) ∧
    ‖even (∏ i ∈ S,u i) (∏ i ∈ S,v i) - (∏ i ∈ S,g i)‖≤
       (∏ i ∈ S,m i)*((∑ i ∈ S,e i)+(∑ i ∈ S,o i)^2) := by
  classical
  have mn (i):0≤m i:=(norm_nonneg _).trans (pu i)
  induction S using Finset.induction_on with
  | empty => simp [even,odd]
  | @insert i T h ih =>
    let U:=∏ j ∈ T,u j
    let V:=∏ j ∈ T,v j
    let A:=∏ j ∈ T,g j
    let M:=∏ j ∈ T,m j
    let E:=∑ j ∈ T,e j
    let O:=∑ j ∈ T,o j
    have M0:0≤M:=prod_nonneg fun j _=>mn j
    have O0:0≤O:=sum_nonneg fun j _=>eo j
    have bound(f:ι→ℂ)(hf:∀j,‖f j‖≤m j):‖∏ j ∈ T,f j‖≤M:=by
      rw [norm_prod]; exact prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hf j)
    have hb:‖even U V‖≤M:=even_le (bound u pu) (bound v pv)
    have ha:‖A‖≤M:=bound g pg
    have hi:‖even (u i) (v i)‖≤m i:=even_le (pu i) (pv i)
    have j1:‖odd U V‖ ≤ M*O:=ih.1
    have j2:‖even U V-A‖≤M*(E+O^2):=ih.2
    simp only [prod_insert h,sum_insert h]
    constructor
    · change ‖odd (u i*U) (v i*V)‖ ≤ m i*M*(o i+O)
      rw [show odd (u i*U) (v i*V) =
        odd (u i) (v i)*even U V+even (u i) (v i)*odd U V by unfold odd even;ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul]
      exact (add_le_add (mul_le_mul (ho i) hb (norm_nonneg _) (mul_nonneg (mn i) (eo i)))
        (mul_le_mul hi j1 (norm_nonneg _) (mn i))).trans_eq (by ring)
    · change ‖even (u i*U) (v i*V) - g i*A‖ ≤ m i*M*(e i+E+(o i+O)^2)
      rw [show even (u i*U) (v i*V)-g i*A =
        (even (u i) (v i)-g i)*A+even (u i) (v i)*(even U V-A)+
        odd (u i) (v i)*odd U V by unfold even odd;ring]
      refine (norm_add_le ..).trans ((add_le_add_right (norm_add_le ..) _).trans ?_)
      rw [norm_mul,norm_mul,norm_mul]
      have en:0≤m i*e i:=(norm_nonneg _).trans (he i)
      refine (add_le_add (add_le_add (mul_le_mul (he i) ha (norm_nonneg _) en)
        (mul_le_mul hi j2 (norm_nonneg _) (mn i)))
        (mul_le_mul (ho i) j1 (norm_nonneg _) (mul_nonneg (mn i) (eo i)))).trans ?_
      have x:=mul_nonneg (mul_nonneg (mn i) M0)
        (add_nonneg (sq_nonneg (o i)) (mul_nonneg (eo i) O0))
      linarith only [x]

theorem square_cube {ι:Type*} [Fintype ι] (r:ι→ℝ) :
    (∑ i,r i^3)^2 ≤ (∑ i,r i^2)*(∑ i,r i^4) := by
  rw [show (∑i,r i^3)=(∑i,r i*r i^2) by apply sum_congr rfl;intros;ring,
    show (∑i,r i^4)=(∑i,(r i^2)^2) by apply sum_congr rfl;intros;ring]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i=>r i^2)

theorem paired {ι:Type*} [Fintype ι] {B:ℝ} {ν:ProbabilityMeasure ℝ}
    (wgt:weightClass ν B) (bn:0≤B) (z d:ι→ℂ) (m:ι→ℝ)
    (hp:∀i,‖tangentWildFactor ν (z i) (d i)‖≤m i)
    (hm:∀i,‖tangentWildFactor ν (-z i) (d i)‖≤m i)
    (hg:∀i,‖G (z i) (d i)‖≤m i) :
    let r:=fun i=>(B+1)*radius (z i) (d i)
    ‖even (∏ i,tangentWildFactor ν (z i) (d i)) (∏ i,tangentWildFactor ν (-z i) (d i)) -
      Complex.exp (∑ i,core (z i) (d i))‖ ≤
      (∏ i,m i)*((K+K^2*(∑ i,r i^2))*(∑ i,r i^4)) := by
  intro r
  have mn (i):0≤m i:=(norm_nonneg _).trans (hp i)
  have rn (i):0≤r i:=mul_nonneg (by positivity) (rnon _ _)
  have a:=product_pair univ _ _ _ m (fun i=>K*r i^4) (fun i=>K*r i^3) hp hm hg
    (fun i=>mul_nonneg Kn (pow_nonneg (rn i) _))
    (fun i=>(relative wgt bn _ _ (hp i) (hm i) (hg i)).1)
    (fun i=>(relative wgt bn _ _ (hp i) (hm i) (hg i)).2)
  rw [Complex.exp_sum]
  refine a.2.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _=>mn i))
  rw [←mul_sum,←mul_sum,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (square_cube r) (sq_nonneg K)]

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 5. Fourth and second moments of the centered design -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ}

theorem sum_sq (y:Vec k) : (∑j,y j)^2 ≤ (k:ℝ)*(∑j,y j^2) := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq univ (fun _:Fin k=>(1:ℝ)) y)

theorem sum_four (y:Vec k) : (∑j,y j^2)^2 ≤ (k:ℝ)*(∑j,y j^4) := by
  rw [show (∑j,y j^4)=(∑j,(y j^2)^2) by apply sum_congr rfl;intros;ring]
  exact sum_sq (fun j=>y j^2)

theorem size_four (y:Vec k) : (size y)^4 ≤ (k:ℝ)*(∑j,y j^4) := by
  have sy:(size y)^2=∑j,y j^2:=sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
  rw [show (size y)^4=((size y)^2)^2 by ring,sy]
  exact sum_four y

theorem centered_fourth [NeZero n] (y:Vec n) :
    (∑i,((y i-(∑h,y h)/n)/√(n:ℝ))^4) ≤ 16*(∑i,y i^4)/(n:ℝ)^2 := by
  let m:=(∑h,y h)/(n:ℝ)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have a:=pow_le_pow_left₀ (sq_nonneg _) (sum_sq y) 2
  rw [mul_pow] at a
  have b:=a.trans (mul_le_mul_of_nonneg_left (sum_four y) (sq_nonneg _))
  have m4:(n:ℝ)*m^4≤∑i,y i^4:=by
    unfold m;rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact le_trans (by ring_nf;exact le_rfl : _≤n*(((∑j,y j)^2)^2))
      ((mul_le_mul_of_nonneg_left b np.le).trans_eq (by ring))
  have s:=sum_le_sum (s:=univ) fun i _=>sum_two_fourth (y i) (-m)
  simp only [←sub_eq_add_neg,show (-m)^4=m^4 by ring,←mul_sum,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have q:(√(n:ℝ))^4=(n:ℝ)^2:=by rw [show (√(n:ℝ))^4=((√(n:ℝ))^2)^2 by ring,sq_sqrt np.le]
  simp only [div_pow,q,←sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change (∑i,(y i-m)^4)≤_
  linarith only [s,m4]

theorem design_fourth [NeZero n] (J:Fin k→Fin p) (x:Rows n p) :
    (∑ i,(size (centeredDesign J x i))^4) ≤ 16*(k:ℝ)*blockFourth J x/n := by
  refine (sum_le_sum (s:=univ) (fun i _=>size_four (centeredDesign J x i))).trans ?_
  rw [←mul_sum,sum_comm]
  have a:=sum_le_sum (s:=univ) fun j _=>centered_fourth (fun i=>x i (J j))
  simp only [←sum_div,←mul_sum] at a
  exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k : (0:ℝ)≤k)).trans_eq
    (by unfold blockFourth;ring)

theorem design_second [NeZero n] (J:Fin k→Fin p) (x:Rows n p) :
    (∑i,(size (centeredDesign J x i))^2) ≤
    (∑j,(∑i,x i (J j)^2)/(n:ℝ)) := by
  have sy(y:Vec k):(size y)^2=∑j,y j^2:=sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  simp only [sy,centeredDesign,div_pow,sq_sqrt np.le]
  rw [sum_comm]
  apply sum_le_sum;intro j _
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ np.le
  let a:=∑h,x h (J j)
  have h: (∑i,(x i (J j)-a/n)^2) = (∑i,x i (J j)^2)-a^2/n := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold a; field_simp;ring
  exact h.le.trans (sub_le_self _ (by positivity))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 6. Quadratic forms and the empirical Gram matrix -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ}
abbrev Table (k:ℕ) := Fin k → Fin k → ℝ

def quad (a:Fin k→ℂ) (t:ℝ) (R:Table k) :=
  (∑ j,∑ l,a j*a l*(R j l:ℂ))/2 - ∑ j,a j*(t:ℂ)/2*(R j j:ℂ)

def total (R:Table k) : ℝ := ∑ j,∑ l,R j l^2
def outer (m:Vec k) : Table k := fun j l=>m j*m l
def av (J:Fin k→Fin p) (x:Rows n p) : Vec k := fun j=>(∑i,x i (J j))/(n:ℝ)
def raw (J:Fin k→Fin p) (x:Rows n p) : Table k :=
  fun j l=>(∑i,x i (J j)*x i (J l))/(n:ℝ)
def pop (J:Fin k→Fin p) (P:ProbabilityMeasure (Vec p)) : Table k :=
  fun j l=>∫y,y (J j)*y (J l) ∂(P:Measure (Vec p))

theorem qsub (a:Fin k→ℂ) (t:ℝ) (R S:Table k) :
    quad a t (R-S)=quad a t R-quad a t S := by
  simp only [quad,Pi.sub_apply,Complex.ofReal_sub,mul_sub,sum_sub_distrib];ring

theorem quad_limit (a:Fin k→ℂ) (t:ℝ) (R:Table k) {d:ℝ} (dn:0≤d)
    (b:∀i j, |R i j|≤d) :
    ‖quad a t R‖ ≤ tangentRadius a t ^ 2 * d := by
  let u:=∑j,‖a j‖
  have un:0≤u:=sum_nonneg fun _ _=>norm_nonneg _
  have l:‖∑j,∑l,a j*a l*(R j l:ℂ)‖≤u^2*d:=by
    refine (norm_sum_le ..).trans ?_
    unfold u;rw [sq,sum_mul,sum_mul];apply sum_le_sum;intro j _
    rw [mul_sum,sum_mul];refine (norm_sum_le ..).trans ?_
    apply sum_le_sum;intro l _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (b j l) (by positivity)
  have v:‖∑j,a j*(t:ℂ)/2*(R j j:ℂ)‖≤(|t|/2*u)*d:=by
    refine (norm_sum_le ..).trans ?_
    unfold u;rw [mul_sum,sum_mul];apply sum_le_sum;intro j _
    rw [norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    norm_num only [Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (b j j) (show 0≤‖a j‖*|t|/2 by positivity)).trans_eq (by ring)
  unfold quad; refine (norm_sub_le ..).trans ?_
  rw [norm_div];norm_num only [Complex.norm_ofNat]
  let w:=|t|/2*u
  have wn:0≤w:=by unfold w;positivity
  have e:u^2/2+w≤(u+√w)^2:=by
    nlinarith [sq_sqrt wn,mul_nonneg un (Real.sqrt_nonneg w)]
  exact (add_le_add (div_le_div_of_nonneg_right l (by norm_num:(0:ℝ)≤2)) v).trans
    ((show _= (u^2/2+w)*d by dsimp [w];ring).le.trans (mul_le_mul_of_nonneg_right e dn))

theorem total_nn (R:Table k) : 0≤total R:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _

theorem entry (R:Table k) (i j:Fin k): |R i j| ≤ √(total R) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,sq_sqrt (total_nn _)]
  exact (single_le_sum (f:=fun l=>R i l^2) (fun _ _=>sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun h=>∑l,R h l^2) (fun _ _=>sum_nonneg fun _ _=>sq_nonneg _) (mem_univ i))

theorem quad_sq (a:Fin k→ℂ) (t:ℝ) (R:Table k) :
    ‖quad a t R‖^2 ≤ tangentRadius a t ^ 4 * total R := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (quad_limit a t R (sqrt_nonneg _) (entry R)) 2).trans_eq ?_
  rw [mul_pow,sq_sqrt (total_nn _)];ring

theorem quad_outer (a:Fin k→ℂ) (t:ℝ) (v:Vec k) :
    ‖quad a t (outer v)‖ ≤ tangentRadius a t ^ 2 * energy v := by
  apply quad_limit _ _ _ (sum_nonneg fun _ _=>sq_nonneg _)
  intro i j
  have e(l:Fin k):v l^2≤energy v:=
    single_le_sum (f:=fun u=>v u^2) (fun _ _=>sq_nonneg _) (mem_univ l)
  unfold outer;rw [abs_mul]
  change |v i| * |v j| ≤ energy v
  nlinarith [e i,e j,sq_abs (v i),sq_abs (v j),sq_nonneg (|v i|-|v j|)]

theorem design_trace [NeZero n] (J:Fin k→Fin p) (x:Rows n p) (R:Table k)
    (diag:∀j,R j j=1) (small:total (raw J x - R) ≤ 1) :
    (∑i,(size (centeredDesign J x i))^2) ≤ 2*(k:ℝ) := by
  refine (design_second J x).trans ?_
  have e(j): (∑i,x i (J j)^2)/(n:ℝ) ≤ 2 := by
    have h:= (entry (raw J x - R) j j).trans (sqrt_le_sqrt small)
    simp only [Pi.sub_apply,diag,raw,Real.sqrt_one,←sq] at h
    linarith [(abs_le.mp h).2]
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun j _=>e j)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 7. Exact effect of centering -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ}

def zRow (a:Fin k→ℂ) (J:Fin k→Fin p) (x:Rows n p) (i:Fin n) :=
  linearWave a (centeredDesign J x i)
def dRow (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) (i:Fin n) :=
  quadraticWave a t (centeredDesign J x i)
def wave (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :=
  let z:=zRow a J x
  let d:=dRow a t J x
  even (∏i,tangentWildFactor ν (z i) (d i)) (∏i,tangentWildFactor ν (-z i) (d i))

def component (ν:ProbabilityMeasure ℝ) (z d:ℂ) :=
  max (max ‖tangentWildFactor ν z d‖ ‖tangentWildFactor ν (-z) d‖) ‖G z d‖
def scale (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :=
  ∏i,component ν (zRow a J x i) (dRow a t J x i)

theorem scale_pos (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :
    0 < scale ν a t J x := by
  apply prod_pos;intro i _
  exact lt_of_lt_of_le (norm_pos_iff.mpr (Complex.exp_ne_zero _)) (le_max_right _ _)

theorem wave_norm (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :
    ‖wave ν a t J x‖ ≤ scale ν a t J x := by
  apply even_le <;> rw [norm_prod] <;> apply prod_le_prod (fun _ _=>norm_nonneg _) <;> intro i _
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)

theorem core_row (a:Fin k→ℂ) (t:ℝ) (y:Vec k) :
    core (linearWave a y) (quadraticWave a t y) = quad a t (outer y) := by
  dsimp [core,linearWave,quadraticWave,quad,outer]
  rw [sq,sum_mul]
  congr 1
  · congr 1;apply sum_congr rfl;intro j _
    rw [mul_sum];apply sum_congr rfl;intro l _
    push_cast;ring
  · apply sum_congr rfl;intro j _;push_cast;ring

theorem cross_center [NeZero n] (J:Fin k→Fin p) (x:Rows n p) (j l:Fin k) :
    (∑i,centeredDesign J x i j * centeredDesign J x i l)=
      (raw J x-outer (av J x)) j l := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have term(i:Fin n): centeredDesign J x i j * centeredDesign J x i l =
      (x i (J j)*x i (J l)-x i (J j)*av J x l-av J x j*x i (J l)+
         av J x j*av J x l)/n := by
    unfold centeredDesign av;rw [div_mul_div_comm,←sq,sq_sqrt np.le];ring
  simp only [term,←sum_div,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Pi.sub_apply,outer,raw,av]
  field_simp;ring

theorem sum_core [NeZero n] (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :
    (∑i,core (zRow a J x i) (dRow a t J x i)) =
      quad a t (raw J x) - quad a t (outer (av J x)) := by
  rw [←qsub]
  simp only [zRow,dRow,core_row,quad,outer,sum_sub_distrib,←sum_div]
  congr 1
  · congr 1; rw [sum_comm]
    apply sum_congr rfl;intro j _
    rw [sum_comm];apply sum_congr rfl;intro l _
    rw [←mul_sum,←Complex.ofReal_sum,cross_center]
  · rw [sum_comm];apply sum_congr rfl;intro j _
    rw [←mul_sum,←Complex.ofReal_sum,cross_center]

theorem core_norm (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :
    ‖Complex.exp (∑i,core (zRow a J x i) (dRow a t J x i))‖ ≤ scale ν a t J x := by
  rw [Complex.exp_sum,norm_prod]
  exact prod_le_prod (fun _ _=>norm_nonneg _) (fun _ _=>le_max_right _ _)

theorem rad_pos (a:Fin k→ℂ) (t:ℝ):0≤tangentRadius a t:=by
  unfold tangentRadius; positivity

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 8. Mean squares of unbounded scores under a bounded tilt -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)


variable {n p k:ℕ}

def score (f:Vec p→ℝ) (I:Finset (Fin n)) (x:Rows n p) := (∑ i ∈ I,f (x i))/(n:ℝ)
def varianceCost (n:ℕ) (S L a:ℝ) := 2*exp (2*L)*S/n+2*(exp (2*L)*|a| *((S+1)/2))^2

theorem score_tilt [NeZero n] (P:ProbabilityMeasure (Vec p))
    {M κ U hi a L S:ℝ} (data:dataClass P M κ U) (hp:0≤hi) (acap:|a| * hi≤L)
    (ℓ:Fin p) (I:Finset (Fin n)) (f:Vec p→ℝ) (fm:Measurable f)
    (fi:Integrable (fun y=>f y^2) (P:Measure (Vec p)))
    (exf:(∫y,f y^2 ∂(P:Measure (Vec p)))≤S)
    (ex0:(∫y,f y ∂(P:Measure (Vec p)))=0) :
    Charge (tiltedRows P n a hi ℓ) (fun x=>score f I x ^ 2) (varianceCost n S L a) := by
  let μ:=tiltedRows P n a hi ℓ
  let u:=fun y:Vec p=>cut hi (y ℓ)
  let g:=fun y:Vec p=>a*u y
  have um:Measurable u:=(cut_measurable hi).comp (measurable_pi_apply ℓ)
  have gm:Measurable g:=measurable_const.mul um
  have cap(y):|g y|≤L:=(abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap)
  let Q:=rowTilt P g gm cap
  let m:=∫y,f y ∂(Q:Measure (Vec p))
  let v:=fun x:Rows n p=>(∑i∈I,(f (x i)-m))/(n:ℝ)
  have law:μ=sample Q n:=sample_tilt_eq P g gm cap n
  have sqi(k:Fin p):Integrable (fun y:Vec p=>(y k)^2) (P:Measure (Vec p)):=by
    apply ((data.1 k).2.2.1.add (integrable_const (1:ℝ))).mono' (((measurable_pi_apply k).pow_const 2).aestronglyMeasurable)
    apply ae_of_all;intro y;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];change y k^2≤y k^4+1;nlinarith only [sq_nonneg (y k^2-1/2)]
  have cup(y:Vec p):u y^2≤y ℓ^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le hi (y ℓ)) 2
  have ui:Integrable (fun y=>u y^2) (P:Measure (Vec p)):=(sqi ℓ).mono' ((um.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact cup y)
  have exu:(∫y,u y^2 ∂(P:Measure (Vec p)))≤1:=(integral_mono ui (sqi ℓ) cup).trans_eq (data.1 ℓ).2.1
  have drift:=finite_second_tilt_drift P f u fm um fi ui cap ex0
  have mb:|m|≤exp (2*L)*|a| *((S+1)/2):=drift.trans (mul_le_mul_of_nonneg_left (by linarith only [exf,exu]) (by positivity))
  have fq:Integrable (fun y=>f y^2) (Q:Measure (Vec p)):=integrable_row_tilt P gm cap fi
  have eqf:(∫y,f y^2 ∂(Q:Measure (Vec p)))≤exp (2*L)*S:=
    (tilted_expectation_bound P gm cap fi (fun y=>sq_nonneg _)).trans (mul_le_mul_of_nonneg_left exf (exp_nonneg _))
  have v0:=iid_block_fluctuation_sq Q I f fm fq
  have ni:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ci:(I.card:ℝ)≤n:=by exact_mod_cast (show I.card≤n by simpa only [Finset.card_univ,Fintype.card_fin] using I.card_le_univ)
  have vb:(∫x,(v x)^2 ∂sample Q n)≤exp (2*L)*S/n:=by
    have f0:=integral_nonneg (μ:=(Q:Measure (Vec p))) fun y=>sq_nonneg (f y)
    calc _ ≤ _:=v0.2
         _ ≤ (n:ℝ)*(exp (2*L)*S)/(n:ℝ)^2:=div_le_div_of_nonneg_right (mul_le_mul ci eqf f0 ni.le) (sq_nonneg _)
         _ = _:=by field_simp;ring
  let d:ℝ:=(I.card:ℝ)/n*m
  have dm:|d|≤|m|:=by rw [show |d|=|(I.card:ℝ)/(n:ℝ)| *|m| from abs_mul ..,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) ni.le)];exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one ni).mpr ci)
  have rows(x:Rows n p):score f I x=v x+d:=by
    dsimp only [score,v,d];rw [Finset.sum_sub_distrib (f:=fun i=>f (x i)) (g:=fun _=>m),Finset.sum_const,nsmul_eq_mul];ring
  have one(x:Rows n p):(score f I x)^2≤2*(v x)^2+2*d^2:=by rw [rows];nlinarith only [sq_nonneg (v x-d)]
  have sm:Measurable (score f I):=by unfold score;fun_prop
  have bi:Integrable (fun x=>(score f I x)^2) (sample Q n):=
    ((v0.1.const_mul 2).add (integrable_const (2*d^2))).mono' ((sm.pow_const 2).aestronglyMeasurable)
       (ae_of_all _ fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact one y)
  change Charge μ _ _
  rw [law]
  refine ⟨sm.pow_const _,fun _=>sq_nonneg _,bi,?_⟩
  unfold varianceCost
  have z:=integral_mono bi ((v0.1.const_mul 2).add (integrable_const (2*d^2))) one
  change (∫x,(score f I x)^2 ∂sample Q n)≤(∫x,2*(v x)^2+2*d^2 ∂sample Q n) at z
  rw [integral_add (v0.1.const_mul 2) (integrable_const _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at z
  have dsq:=pow_le_pow_left₀ (abs_nonneg d) (dm.trans mb) 2
  rw [sq_abs] at dsq
  change (∫x,(score f I x)^2 ∂sample Q n)≤2*(∫x,(v x)^2 ∂sample Q n)+2*d^2 at z
  exact z.trans ((add_le_add (mul_le_mul_of_nonneg_left vb (by norm_num : (0:ℝ)≤2))
       (mul_le_mul_of_nonneg_left dsq (by norm_num))).trans_eq (by ring))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 9. First variation of the Gaussian transform -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

/-- The first variation is the raw sample covariance term. The
    centering correction is charged linearly, avoiding a fourth power
    of the empirical mean in this bound. -/
theorem shifted (w u v:ℂ) {m:ℝ} (hw:‖Complex.exp w‖≤m)
    (hs:‖Complex.exp (w+(u-v))‖≤m) :
    ‖Complex.exp (w+(u-v))-Complex.exp w*(1+u)‖ ≤ m*(16*(‖u‖^2+‖v‖)) := by
  have mn:0≤m:=(norm_nonneg _).trans hw
  by_cases h:‖u‖^2+‖v‖≤1/4
  · have a:‖u‖≤1/2:=by nlinarith [norm_nonneg v]
    have b:‖v‖≤1/4:=by linarith [sq_nonneg ‖u‖]
    have sm:‖u-v‖≤1:=(norm_sub_le ..).trans (by linarith)
    have t:=Complex.norm_exp_sub_one_sub_id_le sm
    rw [Complex.exp_add,←mul_sub,norm_mul]
    apply mul_le_mul hw _ (norm_nonneg _) mn
    rw [show Complex.exp (u-v)-(1+u)=(Complex.exp (u-v)-1-(u-v))-v by ring]
    refine (norm_sub_le ..).trans ((add_le_add_right t _).trans ?_)
    have q:=pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    nlinarith [norm_nonneg v,sq_nonneg (‖u‖-‖v‖)]
  · refine (norm_sub_le ..).trans ?_
    rw [norm_mul]
    have l:‖1+u‖≤1+‖u‖:=by simpa using norm_add_le (1:ℂ) u
    refine (add_le_add hs (mul_le_mul hw l (norm_nonneg _) mn)).trans ?_
    have c:1+(1+‖u‖)≤16*(‖u‖^2+‖v‖):=by nlinarith [sq_nonneg (‖u‖-1/2),norm_nonneg v]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left c mn

variable {k n p:ℕ}
def envelope (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :=
  max (scale ν a t J x) ‖Complex.exp (quad a t R)‖
def approx (a:Fin k→ℂ) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :=
  Complex.exp (quad a t R) * (1+quad a t (raw J x - R))

theorem gaussian_shift [NeZero n] (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (R:Table k)
    (J:Fin k→Fin p) (x:Rows n p) {A:ℝ} (bound:tangentRadius a t ≤ A) :
    ‖Complex.exp (∑i,core (zRow a J x i) (dRow a t J x i))-approx a t R J x‖ ≤
       envelope ν a t R J x * (16*(A^4*total (raw J x-R)+A^2*energy (av J x))) := by
  have eq:(∑i,core (zRow a J x i) (dRow a t J x i)) =
      quad a t R+(quad a t (raw J x - R)-quad a t (outer (av J x))) := by
    rw [sum_core,qsub];ring
  have h:‖Complex.exp (∑i,core (zRow a J x i) (dRow a t J x i))‖≤envelope ν a t R J x:=
    (core_norm ν a t J x).trans (le_max_left _ _)
  have nn:= (scale_pos ν a t J x).le.trans (le_max_left (scale ν a t J x) ‖Complex.exp (quad a t R)‖)
  rw [eq] at h ⊢
  refine (shifted _ _ _ (le_max_right _ _) h).trans (mul_le_mul_of_nonneg_left ?_ nn)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add ((quad_sq a t _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rad_pos a t) bound _) (total_nn _)))
    ((quad_outer a t _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (rad_pos a t) bound _) (sum_nonneg fun _ _=>sq_nonneg _)))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 10. Uniform deterministic expansion -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ}

def fourthCoef (k:ℕ) (U:ℝ) :=
  (K+K^2*(U^2*(2*(k:ℝ))))*U^4*16*k

theorem fourth_nn (k:ℕ) (U:ℝ) : 0≤fourthCoef k U := by
  have :=Kn;unfold fourthCoef;positivity

theorem block_nn (J:Fin k→Fin p) (x:Rows n p):0≤blockFourth J x:=by
  unfold blockFourth;positivity

theorem local_pair [NeZero n] {B:ℝ} {ν:ProbabilityMeasure ℝ} (wgt:weightClass ν B)
    (bn:0≤B) (a:Fin k→ℂ) (t:ℝ) (R:Table k) (diag:∀j,R j j=1)
    (J:Fin k→Fin p) (x:Rows n p) {U:ℝ} (bound:(B+1)*tangentRadius a t≤U) :
    ‖wave ν a t J x - Complex.exp (∑i,core (zRow a J x i) (dRow a t J x i))‖ ≤
    envelope ν a t R J x *
      ((fourthCoef k U /n)*blockFourth J x + 2*total (raw J x - R)) := by
  let z:=zRow a J x
  let d:=dRow a t J x
  let m:=fun i=>component ν (z i) (d i)
  let r:=fun i=>(B+1)*radius (z i) (d i)
  let y:=centeredDesign J x
  let H:=envelope ν a t R J x
  have c:scale ν a t J x ≤ H:=le_max_left _ _
  have nn:0≤H:=(scale_pos ν a t J x).le.trans c
  have hp:=fourth_nn k U
  have bp:=block_nn J x
  have fn:0≤fourthCoef k U/n*blockFourth J x:=by positivity
  by_cases sm: total (raw J x - R) ≤ 1
  · have rp(i):0≤r i:=mul_nonneg (by positivity) (rnon _ _)
    have hl(i):r i ≤ U*size (y i):=by
      refine (mul_le_mul_of_nonneg_left (tangent_radius_bound a t (y i))
        (show 0≤B+1 by positivity)).trans ?_
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right bound (sqrt_nonneg _)
    have s (j:ℕ):(∑i,r i^j)≤U^j*(∑i,(size (y i))^j):=by
      rw [mul_sum]
      exact sum_le_sum fun i _=>(pow_le_pow_left₀ (rp i) (hl i) j).trans_eq (mul_pow ..)
    have s₂: (∑i,r i^2)≤U^2*(2*k) :=
      (s 2).trans (mul_le_mul_of_nonneg_left (design_trace J x R diag sm) (sq_nonneg _))
    have s₄: (∑i,r i^4)≤U^4*(16*k*blockFourth J x/n) :=
      (s 4).trans (mul_le_mul_of_nonneg_left (design_fourth J x) (by positivity))
    have sc: (K+K^2*(∑i,r i^2))*(∑i,r i^4) ≤ fourthCoef k U/n*blockFourth J x := by
      have :=Kn
      exact (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left s₂ (sq_nonneg _)) _) s₄
        (sum_nonneg fun _ _=>by positivity) (by positivity)).trans_eq (by unfold fourthCoef;ring)
    have p0:=paired wgt bn z d m
      (fun _=>(le_max_left _ _).trans (le_max_left _ _))
      (fun _=>(le_max_right _ _).trans (le_max_left _ _)) (fun _=>le_max_right _ _)
    have :=Kn
    exact p0.trans (mul_le_mul c (sc.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (total_nn _)))) (by positivity) nn)
  · have f:2 ≤ (fourthCoef k U/n)*blockFourth J x + 2*total (raw J x-R):=by linarith
    refine (norm_sub_le ..).trans ((add_le_add ((wave_norm ..).trans c)
       ((core_norm ..).trans c)).trans ?_)
    exact (show H+H=H*2 by ring).le.trans (mul_le_mul_of_nonneg_left f nn)

def width (U:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :=
  (fourthCoef k U/n)*blockFourth J x+
  (2+16*U^4)*total (raw J x - R)+(16*U^2)*energy (av J x)

/-- Uniform, deterministic expansion of the sign-paired product about
    the population Gaussian core, including the raw Gram derivative. -/
theorem expansion [NeZero n] {B:ℝ} {ν:ProbabilityMeasure ℝ} (wgt:weightClass ν B)
    (bn:0≤B) (a:Fin k→ℂ) (t:ℝ) (R:Table k) (diag:∀j,R j j=1)
    (J:Fin k→Fin p) (x:Rows n p) {U:ℝ} (bound:(B+1)*tangentRadius a t≤U) :
    ‖wave ν a t J x - approx a t R J x‖ ≤ envelope ν a t R J x * width U R J x := by
  have b:= (le_mul_of_one_le_left (rad_pos a t) (by linarith:1≤B+1)).trans bound
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (local_pair wgt bn a t R diag J x bound)
      (gaussian_shift ν a t R J x b)).trans_eq (by unfold width;ring))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 11. Raw covariance and first-moment fluctuations -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U:ℝ}

theorem sqint (data:dataClass P M κ U) (j:Fin p) :
    Integrable (fun y:Vec p=>(y j)^2) (P:Measure (Vec p)):=by
  apply ((data.1 j).2.2.1.add (integrable_const (1:ℝ))).mono'
    (((measurable_pi_apply j).pow_const 2).aestronglyMeasurable)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change y j^2≤y j^4+1
  nlinarith only [sq_nonneg (y j^2-1/2)]

theorem cross_int (data:dataClass P M κ U) (j l:Fin p) :
    Integrable (fun y:Vec p=>y j*y l) (P:Measure (Vec p)) ∧
    Integrable (fun y:Vec p=>(y j*y l)^2) (P:Measure (Vec p)) ∧
    (∫y,(y j*y l)^2 ∂(P:Measure (Vec p)))≤M := by
  let f:=fun y:Vec p=>y j*y l
  have fm:Measurable f:=(measurable_pi_apply _).mul (measurable_pi_apply _)
  have hp(x:Vec p):f x^2 ≤ (x j^4+x l^4)/2:=by
    dsimp only [f];nlinarith only [sq_nonneg (x j^2-x l^2)]
  have iq:= ((data.1 j).2.2.1.add (data.1 l).2.2.1).div_const (2:ℝ)
  have i2:Integrable (fun x=>f x^2) (P:Measure (Vec p)):=by
    apply iq.mono' (fm.pow_const 2).aestronglyMeasurable
    filter_upwards with x;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hp x
  refine ⟨((memLp_two_iff_integrable_sq fm.aestronglyMeasurable).mpr i2).integrable one_le_two,i2,?_⟩
  have h:=integral_mono i2 iq hp
  change _≤∫x,(x j^4+x l^4)/2 ∂(P:Measure (Vec p)) at h
  rw [integral_div,integral_add (data.1 j).2.2.1 (data.1 l).2.2.1] at h
  exact h.trans (by linarith [(data.1 j).2.2.2,(data.1 l).2.2.2])

theorem pop_diag (data:dataClass P M κ U) (J:Fin k→Fin p) (j:Fin k) :
    pop J P j j = 1 := by simp only [pop,←sq,(data.1 (J j)).2.1]

theorem gram_tilt [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p) {hi a L:ℝ}
    (hp:0≤hi) (acap:|a| *hi≤L) (ℓ:Fin p) (j l:Fin k) :
    Charge (tiltedRows P n a hi ℓ) (fun x=>(raw J x j l-pop J P j l)^2)
      (varianceCost n M L a) := by
  let f:=fun y:Vec p=>y (J j)*y (J l)
  let m:=pop J P j l
  let u:=fun y=>f y-m
  let μ:Measure (Vec p):=P
  have fm:Measurable f:=(measurable_pi_apply _).mul (measurable_pi_apply _)
  obtain ⟨fi,si,bd⟩:=cross_int data (J j) (J l)
  have fi':Integrable f μ:=fi
  have si':Integrable (fun x=>f x^2) μ:=si
  have z:(∫y,u y ∂μ)=0:=by
    unfold u; rw [integral_sub fi' (integrable_const _)]
    simp [μ,m,pop,f]
  have i2:Integrable (fun y=>u y^2) μ:=by
    simp only [u,sub_sq]
    exact (si'.sub ((fi'.const_mul (2:ℝ)).mul_const _)).add (integrable_const _)
  have v:(∫y,u y^2 ∂μ)≤M:=by
    simp only [u,sub_sq]
    erw [integral_add (si'.sub ((fi'.const_mul (2:ℝ)).mul_const m)) (integrable_const _),
      integral_sub si' ((fi'.const_mul (2:ℝ)).mul_const m),integral_mul_const,integral_const_mul]
    change (∫y,f y^2 ∂μ)-2*m*m+(∫_:Vec p,m^2 ∂μ)≤M
    have eq:(∫_:Vec p,m^2 ∂μ)=m^2:=by simp [μ]
    rw [eq]
    change (∫y,f y^2 ∂μ)≤M at bd
    nlinarith only [bd,sq_nonneg m]
  have r:=score_tilt P data hp acap ℓ (univ:Finset (Fin n)) u (fm.sub_const _) i2 v z
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have eq(x:Rows n p):score u univ x=raw J x j l-pop J P j l:=by
    simp only [score,u,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,f,m,raw]
    field_simp
  simp_rw [eq] at r
  exact r

theorem sum_charge {α:Type*} [MeasurableSpace α] {μ:Measure α} {b:ℝ} {f:Fin k→α→ℝ}
    (h:∀j,Charge μ (f j) b):
    Charge μ (fun x=>∑j,f j x) (k*b) := by
  refine ⟨Finset.measurable_sum _ (fun j _=>(h j).meas),fun x=>sum_nonneg
    (fun j _=>(h j).nn x),integrable_finset_sum _ (fun j _=>(h j).int),?_⟩
  rw [integral_finset_sum _ (fun j _=>(h j).int)]
  simpa using (sum_le_sum (s:=univ) (fun j _=>(h j).est))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 12. Mean cost of the expansion under crossing tilts -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U:ℝ}

def price (n k:ℕ) (V M L a:ℝ) :=
  (fourthCoef k V/n)*(k*(exp (2*L)*M)) +
  (2+16*V^4)*(k*(k*varianceCost n M L a))+(16*V^2)*(k*varianceCost n 1 L a)

/-- The same width controls the full family of frequencies and every
    threshold in the radius bound. No change is made to the data matrix. -/
theorem price_tilt [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p) {hi a L:ℝ}
    (hp:0≤hi) (acap:|a| *hi≤L) (ℓ:Fin p) (V:ℝ) :
    Charge (tiltedRows P n a hi ℓ) (width V (pop J P) J) (price n k V M L a) := by
  let μ:=tiltedRows P n a hi ℓ
  let g:=fun y:Vec p=>a*cut hi (y ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have bd(y):|g y|≤L:=(abs_mul ..).trans_le
    ((mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap)
  let Q:=rowTilt P g gm bd
  have eq:μ=sample Q n:=sample_tilt_eq P g gm bd n
  have c₄:Charge μ (blockFourth J) (k*(exp (2*L)*M)):=by
    rw [eq]
    have hh:=fourth_mark_mean (n:=n) Q J (fun j=>tilted_fourth P data (J j) g gm bd)
    exact ⟨by unfold blockFourth;fun_prop,block_nn _,hh.1,hh.2⟩
  have cm(j:Fin k):Charge μ (fun x=>(av J x j)^2) (varianceCost n 1 L a):=
    score_tilt P data hp acap ℓ univ (fun x=>x (J j)) (measurable_pi_apply _) (sqint data _)
      (data.1 (J j)).2.1.le (data.1 (J j)).1
  have c₂:Charge μ (fun x=>total (raw J x-pop J P)) (k*(k*varianceCost n M L a)):=
    sum_charge (f:=fun j x=>∑ l,(raw J x j l-pop J P j l)^2) (fun j=>
      sum_charge (f:=fun l x=>(raw J x j l-pop J P j l)^2)
        (fun l=>gram_tilt data J hp acap ℓ j l))
  have c₁:Charge μ (fun x=>energy (av J x)) (k*varianceCost n 1 L a):=
    sum_charge (f:=fun j x=>(av J x j)^2) cm
  exact ((c₄.mul (div_nonneg (fourth_nn _ _) (Nat.cast_nonneg n))).add
      (c₂.mul (by positivity : 0≤2+16*V^4))).add (c₁.mul (by positivity : 0≤16*V^2))

def varC (S L A:ℝ) := 6*exp (2*L)*S+2*(exp (2*L)*A*((S+1)/2))^2
def cost (k:ℕ) (V M L A:ℝ) :=
  (3*fourthCoef k V)*(k*(exp (2*L)*M)) +
  (2+16*V^4)*(k*(k*varC M L A))+(16*V^2)*(k*varC 1 L A)

theorem var_le {h n:ℕ} [NeZero n] [NeZero h] (hn:n≤3*h)
    {S D L a A:ℝ} (sn:0≤S) (d1:1≤D) (cap:|a|≤A*√D/√n) :
    varianceCost h S L a ≤ varC S L A * (D/n) := by
  have dn:=zero_le_one.trans d1
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<(h:ℝ):=by exact_mod_cast NeZero.pos h
  have hn':(n:ℝ)≤3*h:=by exact_mod_cast hn
  have u:1/(h:ℝ)≤3*(D/n):=by
    rw [←mul_div_assoc,div_le_div_iff₀ hp np]
    nlinarith [mul_le_mul_of_nonneg_right d1 hp.le]
  have v:=pow_le_pow_left₀ (abs_nonneg a) cap 2
  rw [div_pow,mul_pow,sq_sqrt dn,sq_sqrt np.le,sq_abs] at v
  have x:=mul_le_mul_of_nonneg_left u (show 0≤2*exp (2*L)*S by positivity)
  have y:=mul_le_mul_of_nonneg_left v (show 0≤2*(exp (2*L)*((S+1)/2))^2 by positivity)
  unfold varianceCost varC
  rw [mul_pow,mul_pow,sq_abs]
  simp only [div_eq_mul_inv] at x y ⊢
  linarith only [x,y]

theorem fourth_coef_le (k:ℕ) (V:ℝ) {D:ℝ} (d1:1≤D) :
    fourthCoef k (V*√D) ≤ fourthCoef k V*D^3 := by
  have dn:=zero_le_one.trans d1
  unfold fourthCoef
  rw [mul_pow,mul_pow,show (√D)^4=((√D)^2)^2 by ring,sq_sqrt dn]
  have e:=mul_le_mul_of_nonneg_left d1
    (show 0≤K*V^4*16*k*D^2 by have:=Kn;positivity)
  linarith only [e]

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 13. Dependence on sample size and dimension -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {h n k p:ℕ}

theorem price_le [NeZero n] [NeZero h] [NeZero p] (hn:n≤3*h)
    {M L a A:ℝ} (mn:0≤M) (cap:|a|≤A*√(logSize n p)/√n) (V:ℝ) :
    price h k (V*√(logSize n p)) M L a ≤ cost k V M L A * rate n p^2 := by
  let D:=logSize n p
  have d1:1≤D:=logSize_ge_one _ _
  have dn:=zero_le_one.trans d1
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<(h:ℝ):=by exact_mod_cast NeZero.pos h
  have a1:=fourth_coef_le k V d1
  have hh:1/(h:ℝ)≤3/(n:ℝ):=by
    rw [div_le_div_iff₀ hp np,one_mul];exact_mod_cast hn
  have h4:fourthCoef k (V*√D)/h≤(fourthCoef k V *D^3)*(3/n):=by
    rw [←mul_one_div (fourthCoef ..)]
    exact mul_le_mul a1 hh (by positivity) (mul_nonneg (fourth_nn ..) (by positivity))
  have b4:=mul_le_mul_of_nonneg_right h4 (show 0≤(k:ℝ)*(exp (2*L)*M) by positivity)
  have d2:1≤D^2:=one_le_pow₀ d1
  have h₂:2+16*(V*√D)^4≤(2+16*V^4)*D^2:=by
    rw [mul_pow,show (√D)^4=((√D)^2)^2 by ring,sq_sqrt dn];linarith only [d2]
  have h₁:16*(V*√D)^2≤(16*V^2)*D^2:=by
    rw [mul_pow,sq_sqrt dn,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by nlinarith: D ≤ D^2) (by positivity)) (by norm_num)
  have vn(S:ℝ)(s0:0≤S):0≤varianceCost h S L a:=by unfold varianceCost;positivity
  have kn:0≤(k:ℝ):=by positivity
  have b₂:=mul_le_mul h₂ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (var_le hn mn d1 cap) kn) kn) (mul_nonneg kn (mul_nonneg kn (vn M mn))) (by positivity)
  have b₁:=mul_le_mul h₁ (mul_le_mul_of_nonneg_left
      (var_le hn zero_le_one d1 cap) kn) (mul_nonneg kn (vn 1 zero_le_one)) (by positivity)
  rw [rate_sq]
  exact (add_le_add (add_le_add b4 b₂) b₁).trans_eq (by unfold cost;dsimp [D];ring)

theorem under_tilt [NeZero n] [NeZero h] [NeZero p] (hn:n≤3*h) (P:ProbabilityMeasure (Vec p))
    {M κ U hi a L A:ℝ} (data:dataClass P M κ U) (mn:0≤M)
    (hp:0≤hi) (acap:|a| *hi≤L) (cap:|a|≤A*√(logSize n p)/√n)
    (ℓ:Fin p) (J:Fin k→Fin p) (V:ℝ) :
    Charge (tiltedRows P h a hi ℓ) (width (V*√(logSize n p)) (pop J P) J)
      (cost k V M L A * rate n p^2) := by
  have q:=price_tilt (n:=h) data J hp acap ℓ (V*√(logSize n p))
  exact ⟨q.meas,q.nn,q.int,q.est.trans (price_le hn mn cap V)⟩

theorem ordinary [NeZero n] [NeZero h] [NeZero p] (hn:n≤3*h) (P:ProbabilityMeasure (Vec p))
    {M κ U:ℝ} (data:dataClass P M κ U) (mn:0≤M) (J:Fin k→Fin p) (V:ℝ) :
    Charge (sample P h) (width (V*√(logSize n p)) (pop J P) J)
      (cost k V M 0 0 * rate n p^2) := by
  have q:=under_tilt hn P data mn (le_refl 0) (a:=0) (L:=0) (by simp)
    (A:=0) (by simp) (0:Fin p) J V
  simpa [tiltedRows] using q

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 14. Two disjoint groups of rows -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {h n l k p:ℕ}
theorem split_average [NeZero h] [NeZero l] (f:Fin (h+l)→ℝ) (c:ℝ) :
    ((∑i,f i)/((h:ℝ)+l)-c)^2 ≤ ((∑i:Fin h,f (Fin.castAdd l i))/h-c)^2+
      ((∑i:Fin l,f (Fin.natAdd h i))/l-c)^2 := by
  let a:=(∑i:Fin h,f (Fin.castAdd l i))
  let b:=(∑i:Fin l,f (Fin.natAdd h i))
  have hp:0<(h:ℝ):=by exact_mod_cast NeZero.pos h
  have lp:0<(l:ℝ):=by exact_mod_cast NeZero.pos l
  rw [Fin.sum_univ_add]
  change ((a+b)/((h:ℝ)+l)-c)^2≤(a/h-c)^2+(b/l-c)^2
  rw [show (a+b)/((h:ℝ)+l)-c=(h*(a/h-c)+l*(b/l-c))/((h:ℝ)+l) by field_simp;ring,
    div_pow,div_le_iff₀ (by positivity)]
  have e:=sq_nonneg (l*(a/h-c)-h*(b/l-c))
  have d:=mul_nonneg (show 0≤2*(h:ℝ)*l by positivity)
    (add_nonneg (sq_nonneg (a/h-c)) (sq_nonneg (b/l-c)))
  linarith only [e,d]

theorem split_fourth [NeZero h] [NeZero l] (J:Fin k→Fin p) (x:Rows (h+l) p) :
    blockFourth J x ≤ blockFourth J (halves h l x).1 + blockFourth J (halves h l x).2 := by
  let a:=∑j,∑i:Fin h,x (Fin.castAdd l i) (J j)^4
  let b:=∑j,∑i:Fin l,x (Fin.natAdd h i) (J j)^4
  have hp:0<(h:ℝ):=by exact_mod_cast NeZero.pos h
  have lp:0<(l:ℝ):=by exact_mod_cast NeZero.pos l
  have e:(∑j,∑i:Fin (h+l),x i (J j)^4)=a+b:=by
    unfold a b;rw [←sum_add_distrib]
    apply sum_congr rfl;intro j _;rw [Fin.sum_univ_add]
  unfold blockFourth;rw [e,Nat.cast_add,add_div]
  exact add_le_add (div_le_div_of_nonneg_left (by unfold a;positivity) hp (by linarith))
    (div_le_div_of_nonneg_left (by unfold b;positivity) lp (by linarith))

theorem split_width [NeZero h] [NeZero l] (R:Table k) (J:Fin k→Fin p) (x:Rows (h+l) p) (U:ℝ) :
    width U R J x ≤ width U R J (halves h l x).1 + width U R J (halves h l x).2 := by
  let y:=(halves h l x).1
  let z:=(halves h l x).2
  have s1:energy (av J x)≤energy (av J y)+energy (av J z):=by
    unfold energy;rw [←sum_add_distrib];apply sum_le_sum;intro j _
    simpa only [av,Nat.cast_add,sub_zero] using split_average (h:=h) (l:=l) (fun i=>x i (J j)) 0
  have s2:total (raw J x-R)≤total (raw J y-R)+total (raw J z-R):=by
    unfold total;rw [←sum_add_distrib];apply sum_le_sum;intro j _
    rw [←sum_add_distrib];apply sum_le_sum;intro m _
    simp only [raw,Nat.cast_add,Pi.sub_apply]
    exact split_average (h:=h) (l:=l) (fun i=>x i (J j)*x i (J m)) (R j m)
  have hp:0<(h:ℝ):=by exact_mod_cast NeZero.pos h
  have lp:0<(l:ℝ):=by exact_mod_cast NeZero.pos l
  have u:=fourth_nn k U
  have s3:fourthCoef k U/((h+l:ℕ):ℝ)*blockFourth J x ≤
      fourthCoef k U/h*blockFourth J y + fourthCoef k U/l*blockFourth J z := by
    rw [Nat.cast_add]
    refine (mul_le_mul_of_nonneg_left (split_fourth J x) (by positivity:
      0≤fourthCoef k U/((h:ℝ)+l))).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left u hp (by linarith)) (block_nn ..))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left u lp (by linarith)) (block_nn ..))
  have q:=add_le_add (add_le_add s3
    (mul_le_mul_of_nonneg_left s2 (show 0≤2+16*U^4 by positivity)))
    (mul_le_mul_of_nonneg_left s1 (show 0≤16*U^2 by positivity))
  exact q.trans_eq (by unfold width;unfold y z;ring)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 15. Centering of the first variation -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {α:Type*} [MeasurableSpace α] {n k p:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U:ℝ}

theorem quadratic_integral (μ:Measure α) (a:Fin k→ℂ) (t:ℝ) (f:α→Table k)
    (hi:∀j l,Integrable (fun y=>f y j l) μ) :
    Integrable (fun y=>quad a t (f y)) μ ∧
      (∫y,quad a t (f y) ∂μ) = quad a t (fun j l=>∫y,f y j l ∂μ) := by
  let g:=fun j l y=>a j*a l*(f y j l:ℂ)
  let h:=fun j y=>a j*(t:ℂ)/2*(f y j j:ℂ)
  have gi(j l):Integrable (g j l) μ:=((hi j l).ofReal (𝕜:=ℂ)).const_mul _
  have hi'(j):Integrable (h j) μ:=((hi j j).ofReal (𝕜:=ℂ)).const_mul _
  have si(j):Integrable (fun y=>∑l,g j l y) μ:=integrable_finset_sum _ fun l _=>gi j l
  have S:Integrable (fun y=>(∑j,∑l,g j l y)/2) μ:=
    (integrable_finset_sum _ fun j _=>si j).div_const _
  have H:Integrable (fun y=>∑j,h j y) μ:=integrable_finset_sum _ fun j _=>hi' j
  refine ⟨S.sub H,?_⟩
  unfold quad
  rw [integral_sub S H,integral_div,integral_finset_sum _ (fun j _=>si j),
    integral_finset_sum _ (fun j _=>hi' j)]
  simp_rw [integral_finset_sum _ (fun l _=>gi _ l)]
  simp only [g,h,integral_const_mul,integral_complex_ofReal]

theorem raw_expect [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p) (j l:Fin k):
    Integrable (fun x=>raw J x j l) (sample P n) ∧
    (∫x,raw J x j l ∂sample P n) = pop J P j l := by
  let f:=fun y:Vec p=>y (J j)*y (J l)
  have fm:Measurable f:=(measurable_pi_apply _).mul (measurable_pi_apply _)
  have fi:Integrable f (P:Measure (Vec p)):=(cross_int data _ _).1
  have i1(i:Fin n):Integrable (fun x:Rows n p=>f (x i)) (sample P n):=
    ((sample_row_preserving P i).integrable_comp fm.aestronglyMeasurable).mpr fi
  have e1(i:Fin n):(∫x:Rows n p,f (x i) ∂sample P n)=pop J P j l:=by
    have r:=integral_map (μ:=sample P n) (sample_row_preserving P i).measurable.aemeasurable fm.aestronglyMeasurable
    rw [(sample_row_preserving P i).map_eq] at r
    exact r.symm
  refine ⟨(integrable_finset_sum _ (fun i _=>i1 i)).div_const _,?_⟩
  change (∫x:Rows n p,(∑i,f (x i))/(n:ℝ) ∂sample P n)=_
  rw [integral_div,integral_finset_sum _ (fun i _=>i1 i)]
  simp only [e1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  field_simp

/-- The linear part is centered at every deterministic contour. -/
theorem centered_response [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p)
    (a:Fin k→ℂ) (t:ℝ):
    Integrable (fun x=>quad a t (raw J x-pop J P)) (sample P n) ∧
    (∫x,quad a t (raw J x-pop J P) ∂sample P n)=0 := by
  have h:=quadratic_integral (sample P n) a t (raw J)
    (fun j l=>(raw_expect data J j l).1)
  have e:(fun j l=>∫x,raw J x j l ∂sample P n)=pop J P:=
    funext fun j=>funext fun l=>(raw_expect data J j l).2
  rw [e] at h
  simp_rw [qsub]
  refine ⟨h.1.sub (integrable_const _),?_⟩
  rw [integral_sub h.1 (integrable_const _),h.2]
  simp

theorem mean_approx [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p)
    (a:Fin k→ℂ) (t:ℝ):
    Integrable (approx a t (pop J P) J) (sample P n) ∧
    (∫x,approx a t (pop J P) J x ∂sample P n)=Complex.exp (quad a t (pop J P)) := by
  obtain ⟨hi,h⟩:=centered_response (n:=n) data J a t
  refine ⟨((integrable_const _).add hi).const_mul _,?_⟩
  unfold approx
  rw [integral_const_mul,integral_add (integrable_const _) hi,h]
  simp

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 16. The imaginary axis -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U:ℝ}

theorem imaginary_row {a:Fin k→ℂ} (ha:∀j,(a j).re=0) (t:ℝ) (y:Vec k):
    (linearWave a y).re=0 ∧ (quadraticWave a t y).re=0 := by
  simp [linearWave,quadraticWave,Complex.re_sum,Complex.mul_re,Complex.mul_im,
    ←Complex.ofReal_pow,Complex.div_ofNat_re,ha]

theorem imaginary_core {z d:ℂ} (hz:z.re=0) (hd:d.re=0) :
    (core z d).re ≤ 0 := by
  simp [core,sq,Complex.div_ofNat_re,Complex.mul_re,hz,hd];nlinarith [sq_nonneg z.im]

theorem imaginary_factor (ν:ProbabilityMeasure ℝ) {z d:ℂ} (hz:z.re=0) (hd:d.re=0) :
    ‖tangentWildFactor ν z d‖ ≤ 1 := by
  unfold tangentWildFactor
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans (by simp)
  filter_upwards with w
  simp [Complex.norm_exp,←Complex.ofReal_pow,Complex.mul_re,hz,hd]

theorem imaginary_component (ν:ProbabilityMeasure ℝ) {z d:ℂ} (hz:z.re=0) (hd:d.re=0) :
    component ν z d ≤ 1 := by
  refine max_le (max_le (imaginary_factor ν hz hd)
    (imaginary_factor ν (by simp [hz]) hd)) ?_
  rw [G,Complex.norm_exp]
  exact exp_le_one_iff.mpr (imaginary_core hz hd)

theorem pop_contraction (data:dataClass P M κ U) (J:Fin k→Fin p)
    {a:Fin k→ℂ} (ha:∀j,(a j).re=0) (t:ℝ):
    ‖Complex.exp (quad a t (pop J P))‖ ≤ 1 := by
  let f:=fun x:Vec p=>outer (fun j=>x (J j))
  have h:=quadratic_integral (P:Measure (Vec p)) a t f (fun j l=>(cross_int data _ _).1)
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  change (quad a t (fun j l=>∫y,f y j l ∂(P:Measure (Vec p)))).re≤0
  rw [←h.2]
  have eq:(∫y,(quad a t (f y)).re ∂(P:Measure (Vec p)))=
      (∫y,quad a t (f y) ∂(P:Measure (Vec p))).re:=integral_re h.1
  rw [←eq]
  apply integral_nonpos
  intro x
  let y:=fun j=>x (J j)
  obtain ⟨l,d⟩:=imaginary_row ha t y
  change (quad a t (outer y)).re ≤ 0
  rw [←core_row]
  exact imaginary_core l d

theorem unit_envelope (data:dataClass P M κ U) (ν:ProbabilityMeasure ℝ) (J:Fin k→Fin p)
    {a:Fin k→ℂ} (ha:∀j,(a j).re=0) (t:ℝ) (x:Rows n p):
    envelope ν a t (pop J P) J x ≤ 1 := by
  apply max_le _ (pop_contraction data J ha t)
  apply Finset.prod_le_one
  · intro i _;exact (norm_nonneg _).trans (le_max_right _ _)
  intro i _
  obtain ⟨l,d⟩:=imaginary_row ha t (centeredDesign J x i)
  exact imaginary_component ν l d

theorem width_nn (R:Table k) (J:Fin k→Fin p) (x:Rows n p) (V:ℝ) :
    0 ≤ width V R J x := by
  exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg (fourth_nn ..) (by positivity))
    (block_nn ..)) (mul_nonneg (by positivity) (total_nn _)))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _=>sq_nonneg _))

theorem imaginary_expansion [NeZero n] {B:ℝ} {ν:ProbabilityMeasure ℝ} (wgt:weightClass ν B)
    (bn:0≤B) (data:dataClass P M κ U) (J:Fin k→Fin p) {a:Fin k→ℂ} (ha:∀j,(a j).re=0)
    (t:ℝ) (x:Rows n p) {V:ℝ} (bound:(B+1)*tangentRadius a t≤V):
    ‖wave ν a t J x - approx a t (pop J P) J x‖ ≤ width V (pop J P) J x :=
  (expansion wgt bn a t _ (pop_diag data J) J x bound).trans
    (mul_le_of_le_one_left (width_nn ..) (unit_envelope data ν J ha t x))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 17. The transform under actual wild resampling -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ}
def signedTangent (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) (w:Vec n) (s:ℝ) :=
  ∑j,a j*((s*(∑i,resample x w i (J j))/√n-t/2*coordinateEmpiricalSquare (J j) (resample x w):ℝ):ℂ)

theorem tangent_decompose (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p)
    (w:Vec n) (s:ℝ) :
    signedTangent a t J x w s =
    ∑i,((w i:ℂ)*((s:ℂ)*zRow a J x i)-(w i:ℂ)^2*dRow a t J x i) := by
  have q(j:Fin k):coordinateEmpiricalSquare (J j) (resample x w) =
      ∑i,(w i*centeredDesign J x i j)^2:=by
    simp only [coordinateEmpiricalSquare,resample,centeredDesign,←mul_div_assoc,div_pow,
      sq_sqrt (Nat.cast_nonneg _),sum_div]
  have l(j:Fin k):s*(∑i,resample x w i (J j))/√n=
      ∑i,s*(w i*centeredDesign J x i j):=by
    simp only [resample,centeredDesign,←mul_div_assoc,mul_sum,sum_div]
  simp only [signedTangent,l,q]
  simp only [zRow,dRow,linearWave,quadraticWave,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,mul_sum,←sum_sub_distrib,mul_sub]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  push_cast;ring

theorem tangent_integral (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p)
    (s:ℝ) :
    (∫w,Complex.exp (signedTangent a t J x w s) ∂sample ν n) =
    ∏i,tangentWildFactor ν ((s:ℂ)*zRow a J x i) (dRow a t J x i) := by
  let ms:∀_:Fin n,MeasureSpace ℝ:=fun _=>⟨(ν:Measure ℝ)⟩
  let sf:∀i,@SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume:=
    fun _=>inferInstanceAs (SigmaFinite (ν:Measure ℝ))
  let f:=fun i=>phase ((s:ℂ)*zRow a J x i) (dRow a t J x i)
  simp_rw [tangent_decompose,Complex.exp_sum]
  exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>ℝ) f ms sf

def correction (a:Fin k→ℂ) (t:ℝ) := ∑j,a j*(t:ℂ)/2

def tangentCF (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :=
  let f:=fun s:ℝ=>∫w,Complex.exp (correction a t+signedTangent a t J x w s) ∂sample ν n
  even (f 1) (f (-1))

theorem tangent_eq (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :
    tangentCF ν a t J x=Complex.exp (correction a t)*wave ν a t J x := by
  simp only [tangentCF,Complex.exp_add,integral_const_mul,tangent_integral,
    Complex.ofReal_neg,Complex.ofReal_one,one_mul,neg_mul,wave,even]
  ring

theorem genuine_column (J:Fin k→Fin p) (x:Rows n p) (w:Vec n) (a:Fin k→ℂ) (t:ℝ) :
    correction a t+signedTangent a t J x w 1 =
      ∑j,a j*(tangentColumn t (J j) (resample x w):ℂ) := by
  unfold signedTangent correction tangentColumn
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro j _
  push_cast;ring

theorem correction_unit {a:Fin k→ℂ} (ha:∀j,(a j).re=0) (t:ℝ) :
    ‖Complex.exp (correction a t)‖=1:=by
  rw [Complex.norm_exp]
  simp [correction,Complex.re_sum,Complex.div_ofNat_re,Complex.mul_re,ha]

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 18. Simultaneous bounds at both thresholds -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n h l k p:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U B:ℝ} {ν:ProbabilityMeasure ℝ}

def gaussian (a:Fin k→ℂ) (t:ℝ) (R:Table k) :=
  Complex.exp (correction a t + quad a t R)

def response (a:Fin k→ℂ) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :=
  gaussian a t R * (1+quad a t (raw J x-R))

theorem response_eq (a:Fin k→ℂ) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :
    response a t R J x = Complex.exp (correction a t) * approx a t R J x := by
  unfold response gaussian approx;rw [Complex.exp_add,mul_assoc]

theorem gaussian_eq (a:Fin k→ℂ) (t:ℝ) (R:Table k) (diag:∀j,R j j=1) :
    gaussian a t R = Complex.exp ((∑j,∑l,a j*a l*(R j l:ℂ))/2) := by
  simp only [gaussian,correction,quad,diag,Complex.ofReal_one,mul_one];congr 1;ring

theorem response_mean [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p) (a:Fin k→ℂ) (t:ℝ):
    Integrable (response a t (pop J P) J) (sample P n) ∧
    (∫x,response a t (pop J P) J x ∂sample P n)=gaussian a t (pop J P) := by
  have h:=mean_approx (n:=n) data J a t
  have e:response a t (pop J P) J (n:=n) =
      fun x=>Complex.exp (correction a t) * approx a t (pop J P) J x:=funext (fun x=>response_eq _ _ _ _ x)
  rw [e]
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul,h.2,gaussian,Complex.exp_add]

theorem relative_expansion [NeZero n] (wgt:weightClass ν B) (bn:0≤B)
    (data:dataClass P M κ U) (J:Fin k→Fin p) (a:Fin k→ℂ)
    (t:ℝ) (x:Rows n p) {V:ℝ} (bound:(B+1)*tangentRadius a t≤V) :
    ‖tangentCF ν a t J x - response a t (pop J P) J x‖ ≤
      ‖Complex.exp (correction a t)‖*envelope ν a t (pop J P) J x * width V (pop J P) J x := by
  rw [tangent_eq,response_eq,←mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (expansion wgt bn a t _ (pop_diag data J) J x bound)
    (norm_nonneg _)

theorem fitted_expansion [NeZero n] (wgt:weightClass ν B) (bn:0≤B)
    (data:dataClass P M κ U) (J:Fin k→Fin p) {a:Fin k→ℂ} (ha:∀j,(a j).re=0)
    (t:ℝ) (x:Rows n p) {V:ℝ} (bound:(B+1)*tangentRadius a t≤V) :
    ‖tangentCF ν a t J x - response a t (pop J P) J x‖ ≤ width V (pop J P) J x := by
  rw [tangent_eq,response_eq,←mul_sub,norm_mul,correction_unit ha,one_mul]
  exact imaginary_expansion wgt bn data J ha t x bound

/-- Simultaneous for every choice of the two cutoffs, even when
    recomputed on the full sample. Each width uses just one group. -/
theorem paired_thresholds [NeZero h] [NeZero l] [NeZero (h+l)]
    (wgt:weightClass ν B) (bn:0≤B) (data:dataClass P M κ U) (J:Fin k→Fin p)
    (x:Rows (h+l) p) {V:ℝ} (u:Bool→Fin k→ℂ) (t:Bool→ℝ)
    (im:∀b j,(u b j).re=0) (bound:∀b,(B+1)*tangentRadius (u b) (t b)≤V) :
    let er:=fun b=>‖tangentCF ν (u b) (t b) J x - response (u b) (t b) (pop J P) J x‖
    max (er true) (er false) ≤
      width V (pop J P) J (halves h l x).1 + width V (pop J P) J (halves h l x).2 := by
  intro er
  exact (max_le (fitted_expansion wgt bn data J (im true) _ x (bound true))
      (fitted_expansion wgt bn data J (im false) _ x (bound false))).trans
        (split_width _ J x V)

/-- A single pair of measurable widths works for the entire Fourier ball,
    simultaneously under the untilted law and every crossing tilt in range. -/
theorem two_widths [NeZero h] [NeZero l] [NeZero (h+l)] [NeZero p]
    (hh:h+l≤3*h) (hl:h+l≤3*l) (wgt:weightClass ν B) (bn:0≤B)
    (data:dataClass P M κ U) (mn:0≤M) (J:Fin k→Fin p) (V A L:ℝ) :
    let n:=h+l
    let D:=logSize n p
    let ok:=fun {b:ℕ} (f:Rows b p→ℝ) =>
      Charge (sample P b) f (cost k V M 0 0 * rate n p^2) ∧
      ∀ (j:Fin p) (a H:ℝ), 0≤H → |a| *H≤L → |a|≤A*√D/√n →
        Charge (tiltedRows P b a H j) f (cost k V M L A * rate n p^2)
    ∃ f:Rows h p→ℝ,∃ g:Rows l p→ℝ, ok f ∧ ok g ∧
      ∀(x:Rows (h+l) p) (u:Fin k→ℂ) (t:ℝ), (∀j,(u j).re=0) →
       (B+1)*tangentRadius u t≤V*√D →
       ‖tangentCF ν u t J x - response u t (pop J P) J x‖ ≤
          f (halves h l x).1 + g (halves h l x).2 := by
  intro n D ok
  have priceW {b:ℕ} [NeZero b] (hb:n≤3*b):ok (width (n:=b) (V*√D) (pop J P) J):=
    ⟨ordinary hb P data mn J V,fun j _ _ hp ac cap=>under_tilt hb P data mn hp ac cap j J V⟩
  exact ⟨_,_,priceW hh,priceW hl,fun x _ _ im bd=>
    (fitted_expansion wgt bn data J im _ x bd).trans (split_width _ J x _)⟩

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 19. A single marked row -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

/-- An expansion with a centered mark on one row.
    The observed row and the mark can be arbitrarily dependent. -/
def plus (z d:ℂ) := Complex.exp (z-d)
def minus (z d:ℂ) := Complex.exp (-z-d)
def C : ℝ := 4+tangentTaylorConstant 0
theorem Cn:0≤C:=by unfold C tangentTaylorConstant;positivity

theorem waves {z d:ℂ} (hz:z.re=0) (hd:d.re=0) :
    ‖plus z d‖≤1 ∧ ‖minus z d‖≤1 := by
  simp [plus,minus,Complex.norm_exp,hz,hd]

theorem odd_cubic {z d:ℂ} (hz:z.re=0) (hd:d.re=0) :
    ‖odd (plus z d) (minus z d)-z‖≤tangentTaylorConstant 0*radius z d^3 ∧
    ‖even (plus z d) (minus z d)-(1+core z d)‖≤tangentTaylorConstant 0*radius z d^3 := by
  have f:=tangent_wave_remainder z d 0 (by simp [hz,hd])
  have g:=tangent_wave_remainder (-z) d 0 (by simp [hz,hd])
  rw [neg_sq,norm_neg] at g
  let u:=1+z+z^2/2-d
  let v:=1+ -z+z^2/2-d
  constructor
  · rw [show odd (plus z d) (minus z d)-z =
       odd (plus z d-u) (minus z d-v) by unfold u v odd;ring]
    exact odd_le f g
  · rw [show even (plus z d) (minus z d)-(1+core z d) =
       even (plus z d-u) (minus z d-v) by unfold u v core even;ring]
    exact even_le f g

theorem pair_sizes {z d:ℂ} (hz:z.re=0) (hd:d.re=0) :
    ‖even (plus z d) (minus z d)-1‖≤C*radius z d^2 ∧
    ‖odd (plus z d) (minus z d)‖≤C*radius z d := by
  let r:=radius z d
  have rn:=rnon z d
  have cn:0≤tangentTaylorConstant 0:=by unfold tangentTaylorConstant;positivity
  have lo:4≤C:=le_add_of_nonneg_right cn
  by_cases h:r≤1
  · have h3:r^3≤r^2:=pow_le_pow_of_le_one rn h (by decide)
    have h2:r^2≤r:=by simpa using pow_le_pow_of_le_one rn h (by decide:1≤2)
    have q:=odd_cubic hz hd
    constructor
    · rw [show even (plus z d) (minus z d)-1=even (plus z d) (minus z d)-(1+core z d)+core z d by ring]
      refine (norm_add_le ..).trans ((add_le_add q.2 (core_le z d)).trans ?_)
      unfold C;change tangentTaylorConstant 0*r^3+r^2≤(4+tangentTaylorConstant 0)*r^2
      linarith only [mul_le_mul_of_nonneg_left h3 cn,sq_nonneg r]
    · rw [show odd (plus z d) (minus z d)=(odd (plus z d) (minus z d)-z)+z by ring]
      have zr:‖z‖≤r:=le_add_of_nonneg_right (sqrt_nonneg _)
      refine (norm_add_le ..).trans ((add_le_add q.1 zr).trans ?_)
      change tangentTaylorConstant 0*r^3+r≤(4+tangentTaylorConstant 0)*r
      linarith only [mul_le_mul_of_nonneg_left (h3.trans h2) cn,rn]
  · have h1:1≤r:=le_of_not_ge h
    obtain ⟨l,u⟩:=waves hz hd
    constructor
    · refine (norm_sub_le ..).trans ((add_le_add (even_le l u) norm_one.le).trans ?_)
      exact le_trans (by norm_num:(1:ℝ)+1≤4*1)
        (mul_le_mul lo (one_le_pow₀ h1) zero_le_one Cn)
    · exact (odd_le l u).trans (h1.trans (le_mul_of_one_le_left rn (by linarith)))

theorem odd_power (m:ℕ) {u v:ℂ} (hu:‖u‖≤1) (hv:‖v‖≤1) :
    ‖odd (u^m) (v^m)‖≤m*‖odd u v‖ := by
  induction m with
  | zero=>simp [odd]
  | succ m ih=>
    have eu:‖u^m‖≤1:=by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hu
    have ev:‖v^m‖≤1:=by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hv
    rw [show odd (u^(m+1)) (v^(m+1)) =
      odd (u^m) (v^m)*even u v + even (u^m) (v^m)*odd u v by unfold odd even;ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,Nat.cast_succ]
    exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (even_le hu hv)).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (even_le eu ev))).trans_eq (by ring)

theorem marked_power (m:ℕ) (a b:ℂ) {u v:ℂ} (hu:‖u‖≤1) (hv:‖v‖≤1) :
    ‖even (a*u^m) (b*v^m)‖≤‖even a b‖+‖odd a b‖*(m*‖odd u v‖) := by
  have eu:‖u^m‖≤1:=by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hu
  have ev:‖v^m‖≤1:=by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hv
  rw [show even (a*u^m) (b*v^m) = even a b*even (u^m) (v^m)+odd a b*odd (u^m) (v^m)
    by unfold even odd;ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (even_le eu ev))
    (mul_le_mul_of_nonneg_left (odd_power m hu hv) (norm_nonneg _))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 20. A product integral with one distinguished factor -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {α:Type*} [MeasurableSpace α] {n:ℕ}

def mark (H:α→ℂ) (x:Fin n→α):ℂ := (∑i,H (x i))/(n:ℂ)
def tensor (f:α→ℂ) (x:Fin n→α):ℂ := ∏i,f (x i)
def observed (f g:α→ℂ) (x:Fin n→α):ℂ := even (tensor f x) (tensor g x)
def integralMark (P:ProbabilityMeasure α) (n:ℕ) (H f:α→ℂ) :=
  (∫y,H y*f y ∂(P:Measure α)) * (∫y,f y ∂(P:Measure α))^(n-1)

omit [MeasurableSpace α] in
theorem tensor_norm (f:α→ℂ) (b:∀y,‖f y‖≤1) (x:Fin n→α) :
    ‖tensor f x‖≤1 := by
  rw [tensor,norm_prod];exact prod_le_one (fun _ _=>norm_nonneg _) (fun _ _=>b _)

theorem marked_exact (P:ProbabilityMeasure α) (i:Fin n) (H f:α→ℂ) :
    (∫x,H (x i)*tensor f x ∂sample P n)=integralMark P n H f := by
  classical
  let μ:Measure α:=P
  let g:=fun (j:Fin n) (y:α)=>if j=i then H y*f y else f y
  have pt(x:Fin n→α):(∏j,g j (x j))=H (x i)*tensor f x:=by
    rw [←mul_prod_erase _ _ (mem_univ i),tensor,←mul_prod_erase _ _ (mem_univ i)]
    rw [show g i (x i)=H (x i)*f (x i) by simp [g],mul_assoc]
    congr 2
    apply prod_congr rfl;intro j hj
    simp only [g,if_neg (mem_erase.mp hj).1]
  let ms:=fun _:Fin n=>(⟨μ⟩:MeasureSpace α)
  have id:=@integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>α) g ms
    (fun _=>inferInstanceAs (SigmaFinite μ))
  change (∫x:Fin n→α,∏j,g j (x j) ∂sample P n)=∏j,∫y,g j y ∂μ at id
  simp_rw [pt] at id
  rw [id,←mul_prod_erase _ _ (mem_univ i)]
  change _=(∫y,H y*f y ∂μ)*(∫y,f y ∂μ)^(n-1)
  rw [show g i=fun y=>H y*f y by funext y;simp [g]]
  congr 1
  have eq:(∏j ∈ univ.erase i,∫y,g j y ∂μ) = ∏_j ∈ univ.erase i,∫y,f y ∂μ:=by
    apply prod_congr rfl;intro j hj
    rw [show g j=f by funext y;simp [g,(mem_erase.mp hj).1]]
  simp only [eq,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

theorem marked_mean [NeZero n] (P:ProbabilityMeasure α) (H f:α→ℂ)
    (hi:Integrable H (P:Measure α)) (hm:Measurable H)
    (fm:Measurable f) (fb:∀x,‖f x‖≤1) :
    Integrable (fun x=>mark H x*tensor f x) (sample P n) ∧
    (∫x,mark H x*tensor f x ∂sample P n)=integralMark P n H f := by
  let u:=fun (i:Fin n) (x:Fin n→α)=>H (x i)*tensor f x
  have ui(i:Fin n):Integrable (u i) (sample P n):=by
    have ei:=((sample_row_preserving P i).integrable_comp hm.aestronglyMeasurable).mpr hi
    apply ei.norm.mono' (show Measurable (u i) by unfold u tensor;fun_prop).aestronglyMeasurable
    filter_upwards with x
    unfold u;rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (tensor_norm f fb x)
  have eq(x:Fin n→α):mark H x*tensor f x=(∑i,u i x)/(n:ℂ):=by
    unfold mark u;rw [div_mul_eq_mul_div,sum_mul]
  simp_rw [eq]
  refine ⟨(integrable_finset_sum _ (fun i _=>ui i)).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ (fun i _=>ui i)]
  have np:(n:ℂ)≠0:=by exact_mod_cast NeZero.ne n
  simp only [u,marked_exact,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem marked_pair [NeZero n] (P:ProbabilityMeasure α) (H f g:α→ℂ)
    (hi:Integrable H (P:Measure α)) (hm:Measurable H)
    (fm:Measurable f) (fb:∀x,‖f x‖≤1) (gm:Measurable g) (gb:∀x,‖g x‖≤1) :
    Integrable (fun x=>mark H x*observed f g x) (sample P n) ∧
    (∫x,mark H x*observed f g x ∂sample P n)=
      even (integralMark P n H f) (integralMark P n H g) := by
  obtain ⟨a,h⟩:=marked_mean (n:=n) P H f hi hm fm fb
  obtain ⟨b,j⟩:=marked_mean (n:=n) P H g hi hm gm gb
  simp only [observed,even,←mul_div_assoc,mul_add]
  refine ⟨(a.add b).div_const _,?_⟩
  rw [integral_div,integral_add a b,h,j]

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 21. Signed estimate for the average over marked rows -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {α:Type*} [MeasurableSpace α] {n:ℕ}

theorem norm_price {μ:Measure α} {w:α→ℝ} {T:ℝ} (h:Charge μ w T) (g:α→ℂ) {c:ℝ}
    (cn:0≤c) (bd:∀x,‖g x‖≤c*w x) :
    ‖∫x,g x ∂μ‖ ≤ c*T :=
  (norm_integral_le_of_norm_le (h.int.const_mul c) (ae_of_all _ bd)).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.est cn)

theorem unit_int (μ:Measure α) [IsProbabilityMeasure μ] (f:α→ℂ) (fb:∀x,‖f x‖≤1) :
    ‖∫x,f x ∂μ‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (C:=1) (ae_of_all _ fb)).trans (by simp)

theorem estimate (P:ProbabilityMeasure α) (H f g z:α→ℂ)
    (hi:Integrable H (P:Measure α)) (hz:(∫x,H x ∂(P:Measure α))=0)
    (fm:Measurable f) (fb:∀x,‖f x‖≤1) (gm:Measurable g) (gb:∀x,‖g x‖≤1)
    (zi:Integrable z (P:Measure α)) (zz:(∫x,z x ∂(P:Measure α))=0)
    {w:α→ℝ} {T A B D:ℝ} (c:Charge (P:Measure α) w T)
    (an:0≤A) (bn:0≤B) (dn:0≤D)
    (ca:∀x,‖H x*(even (f x) (g x)-1)‖ ≤ A*w x)
    (cb:∀x,‖H x*odd (f x) (g x)‖ ≤ B*w x)
    (cd:∀x,‖odd (f x) (g x)-z x‖ ≤ D*w x) :
    ‖even (integralMark P n H f) (integralMark P n H g)‖ ≤ A*T+B*T*((n:ℝ)*(D*T)) := by
  let μ:Measure α:=P
  have ii (u:α→ℂ) (um:Measurable u) (ub:∀x,‖u x‖≤1) :
      Integrable u μ ∧ Integrable (fun x=>H x*u x) μ:=by
    refine ⟨(integrable_const _).mono' um.aestronglyMeasurable (ae_of_all _ ub),?_⟩
    apply hi.norm.mono' (hi.aestronglyMeasurable.mul um.aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (ub x)
  obtain ⟨fi,hf⟩:=ii f fm fb
  obtain ⟨gi,hg⟩:=ii g gm gb
  let F:=∫x,H x*f x ∂μ
  let G':=∫x,H x*g x ∂μ
  let u:=∫x,f x ∂μ
  let v:=∫x,g x ∂μ
  have i1:Integrable (fun x=>(H x*f x+H x*g x)/2) μ:=(hf.add hg).div_const _
  have i2:Integrable (fun x=>(f x-g x)/2) μ:=(fi.sub gi).div_const _
  have a:=norm_price c (fun x=>H x*(even (f x) (g x)-1)) an ca
  have b:=norm_price c (fun x=>H x*odd (f x) (g x)) bn cb
  have d:=norm_price c (fun x=>odd (f x) (g x)-z x) dn cd
  simp only [even,mul_sub,←mul_div_assoc,mul_add,mul_one] at a
  simp only [odd,←mul_div_assoc,mul_sub] at b
  simp only [odd] at d
  erw [integral_sub i1 hi,integral_div,integral_add hf hg,hz,sub_zero] at a
  erw [integral_div,integral_sub hf hg] at b
  erw [integral_sub i2 zi,integral_div,integral_sub fi gi,zz,sub_zero] at d
  have l:‖even F G'‖≤A*T:=a
  have r:‖odd F G'‖≤B*T:=b
  have s0:‖odd u v‖≤D*T:=d
  have nl:((n-1:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n 1
  exact (marked_power (n-1) F G' (unit_int (P:Measure α) f fb) (unit_int (P:Measure α) g gb)).trans
    (add_le_add l (mul_le_mul r (mul_le_mul nl s0 (norm_nonneg _) (by positivity))
      (by positivity) ((norm_nonneg _).trans r)))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 22. The fourth-moment bound for the marked feature -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p m:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U:ℝ}

def pick (J:Fin k→Fin p) (y:Vec p):Vec k:=fun j=>y (J j)
def quart (J:Fin k→Fin p) (y:Vec p) := (k:ℝ)*∑j,y (J j)^4
def budget (J:Fin k→Fin p) (I:Fin m→Fin p) (y:Vec p):=
  (2+2*(k:ℝ)^2)+2*quart J y+2*quart I y
def budgetCap (k m:ℕ) (M:ℝ) := (2+2*(k:ℝ)^2)+2*(k*(k*M))+2*(m*(m*M))

theorem quart_charge (data:dataClass P M κ U) (J:Fin k→Fin p) :
    Charge (P:Measure (Vec p)) (quart J) (k*(k*M)) := by
  have c(j):Charge (P:Measure (Vec p)) (fun y=>y (J j)^4) M :=
    ⟨(measurable_pi_apply _).pow_const _,fun _=>by positivity,(data.1 (J j)).2.2.1,
      (data.1 (J j)).2.2.2⟩
  exact (sum_charge (f:=fun j (y:Vec p)=>y (J j)^4) c).mul (Nat.cast_nonneg k)

theorem budget_charge (data:dataClass P M κ U) (J:Fin k→Fin p) (I:Fin m→Fin p) :
    Charge (P:Measure (Vec p)) (budget J I) (budgetCap k m M) := by
  let b:=2+2*(k:ℝ)^2
  have hc:Charge (P:Measure (Vec p)) (fun _=>b) b:=
    ⟨measurable_const,fun _=>by dsimp [b];positivity,integrable_const _,by simp⟩
  exact (hc.add ((quart_charge data J).mul (by norm_num:(0:ℝ)≤2))).add
    ((quart_charge data I).mul (by norm_num:(0:ℝ)≤2))

def attributeSize (J:Fin k→Fin p) (y:Vec p) := energy (pick J y)+k

theorem budget_ineq (J:Fin k→Fin p) (I:Fin m→Fin p) (y:Vec p) :
    let H:=attributeSize J y
    let r:=size (pick I y)
    H*r^2≤budget J I y ∧ H*r≤budget J I y ∧ r^3≤budget J I y := by
  intro H r
  have cn:0≤quart J y:=by unfold quart;positivity
  have dn:0≤quart I y:=by unfold quart;positivity
  have a:energy (pick J y)^2≤quart J y:=sum_four _
  have b:r^4≤quart I y:=size_four _
  have c:H^2≤2*quart J y+2*(k:ℝ)^2:=by
    dsimp only [H,attributeSize];nlinarith only [a,sq_nonneg (energy (pick J y)-k)]
  have l:r^2≤1+quart I y:=by nlinarith only [b,sq_nonneg (r^2-1/2)]
  unfold budget
  refine ⟨?_,?_,?_⟩
  · nlinarith only [c,b,sq_nonneg (H-r^2),cn,dn,sq_nonneg (k:ℝ)]
  · nlinarith only [c,l,sq_nonneg (H-r),cn,dn,sq_nonneg (k:ℝ)]
  · nlinarith only [l,b,sq_nonneg (r-r^2),cn,dn,sq_nonneg (k:ℝ)]

def feature (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (P:ProbabilityMeasure (Vec p)) (y:Vec p) :=
  quad a t (outer (pick J y))-quad a t (pop J P)

theorem feature_meas (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (P:ProbabilityMeasure (Vec p)) :
    Measurable (feature a t J P) := by unfold feature quad outer pick;fun_prop

theorem feature_zero (data:dataClass P M κ U) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) :
    Integrable (feature a t J P) (P:Measure (Vec p)) ∧
    (∫y,feature a t J P y ∂(P:Measure (Vec p)))=0 ∧
    ‖quad a t (pop J P)‖ ≤ tangentRadius a t ^ 2 * k := by
  let f:=fun y=>outer (pick J y)
  have h:=quadratic_integral (P:Measure (Vec p)) a t f (fun j l=>(cross_int data _ _).1)
  have he:(∫y,quad a t (f y) ∂(P:Measure (Vec p)))=quad a t (pop J P):=h.2
  refine ⟨h.1.sub (integrable_const _),?_,?_⟩
  · unfold feature
    erw [integral_sub h.1 (integrable_const _),he]
    simp
  · have en:Integrable (fun y=>energy (pick J y)) (P:Measure (Vec p)):=
      integrable_finset_sum _ (fun j _=>sqint data (J j))
    have ee:(∫y,energy (pick J y) ∂(P:Measure (Vec p)))=(k:ℝ):=by
      simp only [energy,pick]
      rw [integral_finset_sum _ (fun j _=>sqint data (J j))]
      simp [(data.1 _).2.1]
    rw [←he]
    refine (norm_integral_le_of_norm_le (en.const_mul (tangentRadius a t^2))
      (ae_of_all _ (fun y=>quad_outer a t (pick J y)))).trans_eq ?_
    rw [integral_const_mul,ee]

theorem feature_bound (data:dataClass P M κ U) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p)
    (y:Vec p) : ‖feature a t J P y‖ ≤ tangentRadius a t ^ 2 * attributeSize J y := by
  refine (norm_sub_le ..).trans ((add_le_add (quad_outer a t (pick J y))
    (feature_zero data a t J).2.2).trans_eq ?_)
  unfold attributeSize;ring

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 23. Recovering the empirical first variation -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p m:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U:ℝ}

theorem mark_eq [NeZero n] (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p)
    (a:Fin k→ℂ) (t:ℝ) (x:Rows n p):
    mark (feature a t J P) x = quad a t (raw J x-pop J P) := by
  have np:(n:ℂ)≠0:=by exact_mod_cast NeZero.ne n
  have s:(∑i,quad a t (outer (pick J (x i)))) = (n:ℂ)*quad a t (raw J x) := by
    simp only [quad,outer,pick,raw,sum_sub_distrib,←sum_div,mul_sub,Complex.ofReal_div,
      Complex.ofReal_sum,Complex.ofReal_natCast]
    congr 1
    · rw [←mul_div_assoc]
      congr 1
      rw [sum_comm,mul_sum]
      apply sum_congr rfl;intro j _
      rw [sum_comm,mul_sum];apply sum_congr rfl;intro l _
      rw [←mul_sum];field_simp
    · rw [sum_comm,mul_sum]
      apply sum_congr rfl;intro j _
      rw [←mul_sum];field_simp;ring
  simp only [mark,feature,sum_sub_distrib,s,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,qsub]
  field_simp;ring

def Z (n:ℕ) (b:Fin m→ℂ) (I:Fin m→Fin p) (y:Vec p) :=
  linearWave b (rawBlockRow n I y)
def Dq (n:ℕ) (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (y:Vec p) :=
  quadraticWave b s (rawBlockRow n I y)
def F (n:ℕ) (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (y:Vec p) :=
  plus (Z n b I y) (Dq n b s I y)
def NegF (n:ℕ) (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (y:Vec p) :=
  minus (Z n b I y) (Dq n b s I y)

theorem Z_mean (data:dataClass P M κ U) (n:ℕ) (b:Fin m→ℂ) (I:Fin m→Fin p) :
    Integrable (Z n b I) (P:Measure (Vec p)) ∧ (∫y,Z n b I y ∂(P:Measure (Vec p)))=0 := by
  have i(j):Integrable (fun y:Vec p=>b j*((y (I j)/√n:ℝ):ℂ)) (P:Measure (Vec p)):=by
    have h:=((memLp_two_iff_integrable_sq (measurable_pi_apply (I j)).aestronglyMeasurable).mpr
      (sqint data (I j))).integrable one_le_two
    exact ((h.div_const _).ofReal (𝕜:=ℂ)).const_mul _
  refine ⟨integrable_finset_sum univ fun j _=>i j,?_⟩
  unfold Z linearWave rawBlockRow
  rw [integral_finset_sum _ (fun j _=>i j)]
  apply sum_eq_zero;intro j _
  rw [integral_const_mul,integral_complex_ofReal,integral_div,(data.1 (I j)).1];simp

theorem raw_rad (n:ℕ) (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (y:Vec p) :
    radius (Z n b I y) (Dq n b s I y) ≤ tangentRadius b s /√n * size (pick I y) := by
  refine (tangent_radius_bound b s (rawBlockRow n I y)).trans_eq ?_
  have eq:size (rawBlockRow n I y) = size (pick I y)/√n := by
    simp only [size,energy,rawBlockRow,pick,div_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div]
    rw [sqrt_div (sum_nonneg fun _ _=>sq_nonneg _)]
  rw [eq];ring

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 24. Dependence on the observed transform -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p m:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U:ℝ}

def observedCF (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (x:Rows n p) :=
  Complex.exp (correction b s)*observed (F n b s I) (NegF n b s I) x

theorem obs_norm (n:ℕ) {b:Fin m→ℂ} (im:∀j,(b j).re=0) (s:ℝ) (I:Fin m→Fin p) (y:Vec p) :
    ‖F n b s I y‖≤1 ∧ ‖NegF n b s I y‖≤1:=by
  obtain ⟨hz,hd⟩:=imaginary_row im s (rawBlockRow n I y)
  exact waves hz hd

theorem obs_unit {b:Fin m→ℂ} (im:∀j,(b j).re=0) (s:ℝ) (I:Fin m→Fin p) (x:Rows n p):
    ‖observedCF b s I x‖ ≤ 1:=by
  rw [observedCF,norm_mul,correction_unit im,one_mul]
  exact even_le (tensor_norm _ (fun y=>(obs_norm n im s I y).1) x)
    (tensor_norm _ (fun y=>(obs_norm n im s I y).2) x)

theorem obs_meas (n:ℕ) (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p):
    Measurable (F n b s I) ∧ Measurable (NegF n b s I):=by
  unfold F NegF Z Dq plus minus linearWave quadraticWave rawBlockRow
  constructor <;> fun_prop

def fee (n:ℕ) (u v T:ℝ) :=
  ((u^2*C*v^2)*T+(u^2*C*v*T)*(tangentTaylorConstant 0*v^3*T))/n

theorem calc_fee [NeZero n] (u v T:ℝ) :
    (u^2*C*(v/√n)^2)*T+(u^2*C*(v/√n))*T*((n:ℝ)*((tangentTaylorConstant 0*(v/√n)^3)*T))=
    fee n u v T := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:=sqrt_pos.mpr np
  unfold fee
  generalize he:√(n:ℝ)=e
  have es:e^2=n:=by rw [←he,sq_sqrt np.le]
  have ep:0<e:=by rw [←he];exact sp
  rw [←es];field_simp;ring

/-- Cancellation against the observed paired tangent wave, which uses
    the same observations as the estimated covariance. -/
theorem first_variation [NeZero n] (data:dataClass P M κ U) (J:Fin k→Fin p)
    (I:Fin m→Fin p) (a:Fin k→ℂ) {b:Fin m→ℂ} (im:∀j,(b j).re=0) (t s:ℝ):
    let h:=fun x:Rows n p=>quad a t (raw J x-pop J P)*observedCF b s I x
    Integrable h (sample P n) ∧
      ‖∫x,h x ∂sample P n‖ ≤ fee n (tangentRadius a t) (tangentRadius b s) (budgetCap k m M) := by
  intro h
  let f:=F n b s I
  let g:=NegF n b s I
  let H:=feature a t J P
  let z:=Z n b I
  let d:=Dq n b s I
  let w:=budget J I
  let u:=tangentRadius a t
  let v:=tangentRadius b s /√n
  let c:=tangentTaylorConstant 0
  have cn:0≤c:=by unfold c tangentTaylorConstant;positivity
  have vn:0≤v:=div_nonneg (rad_pos ..) (sqrt_nonneg _)
  have cc:=Cn
  have hb(y):‖H y‖≤u^2*attributeSize J y:=feature_bound data a t J y
  have rn(y):radius (z y) (d y)≤v*size (pick I y):=raw_rad n b s I y
  have ps(y):‖even (f y) (g y)-1‖≤C*radius (z y) (d y)^2 ∧
      ‖odd (f y) (g y)‖≤C*radius (z y) (d y):=by
    obtain ⟨l,r⟩:=imaginary_row im s (rawBlockRow n I y);exact pair_sizes l r
  have h1(y):‖H y*(even (f y) (g y)-1)‖≤(u^2*C*v^2)*w y:=by
    rw [norm_mul]
    have lo:=(ps y).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rnon ..) (rn y) 2) cc)
    refine (mul_le_mul (hb y) lo (norm_nonneg _) ((norm_nonneg _).trans (hb y))).trans ?_
    exact (show _=u^2*C*v^2*(attributeSize J y*size (pick I y)^2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (budget_ineq J I y).1 (by positivity))
  have h2(y):‖H y*odd (f y) (g y)‖≤(u^2*C*v)*w y:=by
    rw [norm_mul]
    have lo:=(ps y).2.trans (mul_le_mul_of_nonneg_left (rn y) cc)
    refine (mul_le_mul (hb y) lo (norm_nonneg _) ((norm_nonneg _).trans (hb y))).trans ?_
    exact (show _=u^2*C*v*(attributeSize J y*size (pick I y)) by ring).le.trans
      (mul_le_mul_of_nonneg_left (budget_ineq J I y).2.1 (by positivity))
  have h3(y):‖odd (f y) (g y)-z y‖≤(c*v^3)*w y:=by
    obtain ⟨l,r⟩:=imaginary_row im s (rawBlockRow n I y)
    refine ((odd_cubic l r).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rnon ..) (rn y) 3) cn)).trans ?_
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (budget_ineq J I y).2.2 (by positivity)
  have hi:=feature_zero data a t J
  have zm:=Z_mean data n b I
  have fm:=obs_meas n b s I
  have fp(y):‖f y‖≤1:=(obs_norm n im s I y).1
  have gp(y):‖g y‖≤1:=(obs_norm n im s I y).2
  have bound:=estimate (n:=n) P H f g z hi.1 hi.2.1 fm.1 fp fm.2 gp zm.1 zm.2
      (budget_charge data J I) (A:=u^2*C*v^2) (B:=u^2*C*v) (D:=c*v^3)
      (by positivity) (by positivity) (by positivity) h1 h2 h3
  have id:=marked_pair (n:=n) P H f g hi.1 (feature_meas ..) fm.1 fp fm.2 gp
  have he:h=fun x:Rows n p=>Complex.exp (correction b s)*(mark H x*observed f g x):=by
    funext x;unfold H;rw [mark_eq];dsimp only [h,observedCF,f,g];ring
  rw [he]
  refine ⟨id.1.const_mul _,?_⟩
  rw [integral_const_mul,id.2,norm_mul,correction_unit im,one_mul]
  exact bound.trans_eq (calc_fee ..)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 25. Joint estimate for two possibly overlapping blocks -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p m:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U B:ℝ} {ν:ProbabilityMeasure ℝ}

theorem cf_meas (n:ℕ) (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p):
    Measurable (tangentCF ν a t J (n:=n)) := by
  have h(s:ℝ):Measurable (fun x:Rows n p=>
      ∫w,Complex.exp (correction a t+signedTangent a t J x w s) ∂sample ν n) := by
    have fm:Measurable (fun y:Rows n p × Vec n =>
        Complex.exp (correction a t+signedTangent a t J y.1 y.2 s)):=by
      unfold signedTangent coordinateEmpiricalSquare resample;fun_prop
    exact fm.stronglyMeasurable.integral_prod_right'.measurable
  exact ((h 1).add (h (-1))).div_const _

theorem observed_meas (n:ℕ) (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p):
    Measurable (observedCF b s I (n:=n)) := by
  obtain ⟨f,g⟩:=obs_meas n b s I
  unfold observedCF observed tensor even
  fun_prop

theorem gaussian_unit (data:dataClass P M κ U) (J:Fin k→Fin p)
    {a:Fin k→ℂ} (im:∀j,(a j).re=0) (t:ℝ):
    ‖gaussian a t (pop J P)‖ ≤ 1 := by
  rw [gaussian,Complex.exp_add,norm_mul,correction_unit im,one_mul]
  exact pop_contraction data J im t

theorem joint_residual [NeZero n] [NeZero p] (data:dataClass P M κ U) (mn:0≤M)
    (wgt:weightClass ν B) (bn:0≤B) (J:Fin k→Fin p) (I:Fin m→Fin p)
    {a:Fin k→ℂ} {b:Fin m→ℂ} (im:∀j,(a j).re=0) (ib:∀j,(b j).re=0)
    (t s:ℝ) {V:ℝ} (bd:(B+1)*tangentRadius a t ≤ V*√(logSize n p)):
    let h:=fun x:Rows n p=>(tangentCF ν a t J x-response a t (pop J P) J x)*observedCF b s I x
    Integrable h (sample P n) ∧ ‖∫x,h x ∂sample P n‖≤cost k V M 0 0 * rate n p^2 := by
  intro h
  have W:=ordinary (show n≤3*n by omega) P data mn J V
  have hm:AEStronglyMeasurable h (sample P n):=by
    have hi:=(response_mean (n:=n) data J a t).1.aestronglyMeasurable
    exact (((cf_meas n ν a t J).aestronglyMeasurable).sub hi).mul
      (observed_meas n b s I).aestronglyMeasurable
  have est:∀ᵐ x ∂sample P n, ‖h x‖≤width (V*√(logSize n p)) (pop J P) J x:=by
    filter_upwards with x
    dsimp [h];rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (obs_unit ib _ _ x)).trans
      (fitted_expansion wgt bn data J im t x bd)
  exact ⟨W.int.mono' hm est,(norm_integral_le_of_norm_le W.int est).trans W.est⟩

def jointCost (k m:ℕ) (V M:ℝ) :=
  let T:=budgetCap k m M
  cost k V M 0 0 + ((V^2*C*V^2)*T+(V^2*C*V*T)*(tangentTaylorConstant 0*V^3*T))

theorem fee_bound [NeZero n] [NeZero p] (k m:ℕ) (mn:0≤M) {u v V:ℝ}
    (un:0≤u) (vn:0≤v) (ub:u≤V*√(logSize n p)) (vb:v≤V*√(logSize n p)) :
    cost k V M 0 0 * rate n p ^ 2 + fee n u v (budgetCap k m M) ≤
      jointCost k m V M * rate n p ^ 2 := by
  let T:=budgetCap k m M
  let D:=logSize n p
  let W:=V*√D
  have cn:=Cn
  have tn:0≤T:=by unfold T budgetCap;positivity
  have dn:1≤D:=logSize_ge_one _ _
  have d0:=zero_le_one.trans dn
  have c0:0≤tangentTaylorConstant 0:=by unfold tangentTaylorConstant;positivity
  have b1:u^2*C*v^2*T≤W^2*C*W^2*T:=by
    unfold W D;gcongr
  have b2:u^2*C*v*T*(tangentTaylorConstant 0*v^3*T)≤
      W^2*C*W*T*(tangentTaylorConstant 0*W^3*T):=by
    have w0:0≤W:=un.trans ub
    change u≤W at ub;change v≤W at vb
    gcongr
  have b3:W^2*C*W^2*T≤(V^2*C*V^2*T)*D^3:=by
    unfold W;rw [mul_pow,sq_sqrt d0]
    have h:=mul_le_mul_of_nonneg_left dn (show 0≤V^2*C*V^2*T*D^2 by positivity)
    linarith only [h]
  have b4:W^2*C*W*T*(tangentTaylorConstant 0*W^3*T)=
      (V^2*C*V*T*(tangentTaylorConstant 0*V^3*T))*D^3:=by
    unfold W
    calc _ = (V^2*C*V*T*(tangentTaylorConstant 0*V^3*T))*((√D)^2)^3:=by ring
         _ = _:=by rw [sq_sqrt d0]
  unfold jointCost
  rw [add_mul,add_le_add_iff_left,rate_sq]
  refine (div_le_div_of_nonneg_right (add_le_add (b1.trans b3)
      (b2.trans_eq b4)) (Nat.cast_nonneg n)).trans_eq ?_
  unfold T D;ring

/-- A signed bound on the dependence of the two tangent transforms.
    There is no restriction on the overlap between their coordinates. -/
theorem mixed_fourier [NeZero n] [NeZero p] (data:dataClass P M κ U) (mn:0≤M)
    (wgt:weightClass ν B) (bn:0≤B) (J:Fin k→Fin p) (I:Fin m→Fin p)
    {a:Fin k→ℂ} {b:Fin m→ℂ} (im:∀j,(a j).re=0) (ib:∀j,(b j).re=0)
    (t s:ℝ) {V:ℝ} (bd:(B+1)*tangentRadius a t ≤ V*√(logSize n p))
    (bo:tangentRadius b s ≤ V*√(logSize n p)):
    let g:=gaussian a t (pop J P)
    ‖∫x,(tangentCF ν a t J x-g)*observedCF b s I x ∂sample P n‖ ≤
      jointCost k m V M * rate n p^2 := by
  intro g
  let f:=fun x:Rows n p=>(tangentCF ν a t J x-response a t (pop J P) J x)*observedCF b s I x
  let h:=fun x:Rows n p=>quad a t (raw J x-pop J P)*observedCF b s I x
  have eq(x:Rows n p):(tangentCF ν a t J x-g)*observedCF b s I x=f x+g*h x:=by
    unfold f g h response;ring
  have hf:=joint_residual data mn wgt bn J I im ib t s bd
  have hh:=first_variation (n:=n) data J I a ib t s
  simp_rw [eq]
  rw [integral_add hf.1 (hh.1.const_mul _),integral_const_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  have h1:=mul_le_of_le_one_left (norm_nonneg (∫x,h x ∂sample P n)) (gaussian_unit data J im t)
  exact (add_le_add hf.2 (h1.trans hh.2)).trans (fee_bound k m mn
    (rad_pos a t) (rad_pos b s)
    ((le_mul_of_one_le_left (rad_pos a t) (by linarith:1≤B+1)).trans bd) bo)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 26. Density of the multiplier and damping under a real tilt -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
open SelfNormalized.Cramer (phi)
variable {ν:ProbabilityMeasure ℝ} {B:ℝ}
def ScalarGap (ν:ProbabilityMeasure ℝ) (d:ℝ) :=
  ∀u v:ℝ,d*min 1 (u^2) ≤ 1-‖phi (ν:Measure ℝ) (cubicPhase u v 0)‖

theorem gap_of_density (hac:(ν:Measure ℝ)≪volume) :
    ∃d:ℝ,0<d ∧ ScalarGap ν d := by
  obtain ⟨c,cp,gap⟩:=cubic_uniform_gap (ν:Measure ℝ) hac
  refine ⟨c/2,by positivity,?_⟩
  intro u v
  have h:= (mul_le_mul_of_nonneg_left (min_le_min_left (1:ℝ)
    (show u^2≤u^2+v^2+(0:ℝ)^2 by nlinarith [sq_nonneg v])) cp.le).trans (gap u v 0)
  nlinarith only [h,sq_nonneg (1-‖phi (ν:Measure ℝ) (cubicPhase u v 0)‖)]

def tilt (z d:ℂ) (w:ℝ):=z.re*w-d.re*w^2
def mg (ν:ProbabilityMeasure ℝ) (z d:ℂ):=∫w,exp (tilt z d w) ∂(ν:Measure ℝ)
def mag (ν:ProbabilityMeasure ℝ) (z d:ℂ):=
  max (max (mg ν z d) (mg ν (-z) d)) (exp (z.re^2/2-d.re))

theorem mag_pos (ν:ProbabilityMeasure ℝ) (z d:ℂ) : 0<mag ν z d:=
  (exp_pos _).trans_le (le_max_right ..)

theorem tilt_price (wgt:weightClass ν B) (z d:ℂ) :
    Integrable (fun w=>exp (tilt z d w)) (ν:Measure ℝ) ∧
    ‖tangentWildFactor ν z d‖ ≤ mg ν z d := by
  have i:Integrable (fun w=>exp (tilt z d w)) (ν:Measure ℝ):=by
    refine (integrable_const (exp (|z.re| *B+|d.re| *B^2))).mono'
      (show Measurable (fun w=>exp (tilt z d w)) by unfold tilt;fun_prop).aestronglyMeasurable ?_
    filter_upwards [wgt.2.2] with w hw
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    apply (le_abs_self _).trans
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 2) (abs_nonneg _))
  refine ⟨i,norm_integral_le_of_norm_le i ?_⟩
  filter_upwards with w
  simp only [Complex.norm_exp,Complex.sub_re,←Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,tilt,mul_comm,le_refl]

theorem damped_factor (wgt:weightClass ν B) {c:ℝ} (gap:ScalarGap ν c) (z d:ℂ)
    (bd:∀w:ℝ,|w|≤B→|tilt z d w|≤2) :
    ‖tangentWildFactor ν z d‖ ≤ mg ν z d * exp (-(exp (-4)*c)*min 1 (z.im^2)) := by
  let μ:Measure ℝ:=ν
  let h:=fun w=>exp (tilt z d w)
  let u:=cubicPhase z.im (-d.im) 0
  let f:=fun w=>Complex.exp ((u w:ℂ)*Complex.I)
  let q:=fun w=>((h w-exp (-2):ℝ):ℂ)*f w
  have fi:Integrable f μ:=by
    refine (integrable_const (1:ℝ)).mono'
      (show Measurable f by unfold f u cubicPhase;fun_prop).aestronglyMeasurable ?_
    filter_upwards with w;exact (Complex.norm_exp_ofReal_mul_I _).le
  have b:∀ᵐ w ∂μ, exp (-2)≤h w ∧ h w≤exp 2:=wgt.2.2.mono fun w hw=>
    ⟨exp_le_exp.mpr (abs_le.mp (bd w hw)).1,exp_le_exp.mpr (abs_le.mp (bd w hw)).2⟩
  have hi:Integrable h μ:=(tilt_price wgt z d).1
  have hc:Integrable (fun w=>h w-exp (-2)) μ:=hi.sub (integrable_const _)
  have qb:∀ᵐ w ∂μ, ‖q w‖≤h w-exp (-2):=by
    filter_upwards [b] with w hw
    unfold q f
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hw.1)]
  have qi:=hc.mono' (show Measurable q by unfold q f u h tilt cubicPhase;fun_prop).aestronglyMeasurable qb
  have ql:=norm_integral_le_of_norm_le hc qb
  haveI:IsProbabilityMeasure μ:=ν.2
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at ql
  have pt(w:ℝ):Complex.exp ((w:ℂ)*z-(w:ℂ)^2*d)=q w+(exp (-2):ℝ)*f w:=by
    unfold q;push_cast
    rw [sub_mul,sub_add_cancel]
    unfold h f u cubicPhase tilt
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    rw [←Complex.re_add_im (((w:ℂ)*z-(w:ℂ)^2*d))]
    congr 1 <;> simp [←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im] <;> ring
  unfold tangentWildFactor
  simp_rw [pt]
  rw [integral_add qi (fi.const_mul _),integral_const_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have mg2:mg ν z d ≤ exp 2:=by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono_ae hi (integrable_const (exp 2)) (b.mono fun _ hw=>hw.2)
  have v:=gap z.im (-d.im)
  change c*min 1 (z.im^2)≤1-‖∫w,f w ∂μ‖ at v
  have m0:0≤mg ν z d:=integral_nonneg fun _=>exp_nonneg _
  have m1:mg ν z d*exp (-4)≤exp (-2):=by
    refine (mul_le_mul_of_nonneg_right mg2 (exp_nonneg _)).trans_eq ?_
    rw [←exp_add];norm_num
  change ‖∫w,q w ∂μ‖≤mg ν z d-exp (-2) at ql
  have v0:0≤1-‖∫w,f w ∂μ‖:=sub_nonneg.mpr (unit_int μ f (fun _=>(Complex.norm_exp_ofReal_mul_I _).le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) m0)
  linarith only [ql,mul_le_mul_of_nonneg_right m1 v0,
    mul_le_mul_of_nonneg_left v (mul_nonneg m0 (exp_nonneg (-4)))]

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 27. A frequency-independent product for the real part -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ} {ν:ProbabilityMeasure ℝ} {B:ℝ}
def decay (c:ℝ):=min (1/2) (exp (-4)*c)

theorem component_le (wgt:weightClass ν B) (z d:ℂ) :
    component ν z d ≤ mag ν z d := by
  apply max_le_max (max_le_max (tilt_price wgt z d).2 (tilt_price wgt (-z) d).2)
  rw [G,Complex.norm_exp,core,Complex.sub_re,Complex.div_ofNat_re,sq,Complex.mul_re]
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg z.im])

theorem component_damp (wgt:weightClass ν B) {c:ℝ} (gap:ScalarGap ν c)
    (z d:ℂ) (bd:∀w:ℝ,|w|≤B→|z.re*w|+|d.re*w^2|≤2) :
    component ν z d ≤ mag ν z d * exp (-(decay c)*min 1 (z.im^2)) := by
  have prod:exp (-(exp (-4)*c)*min 1 (z.im^2)) ≤ exp (-(decay c)*min 1 (z.im^2)):=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..))
      (le_min zero_le_one (sq_nonneg _)))
  apply max_le
  · have ep:=damped_factor wgt gap z d (fun w hw=>(abs_sub ..).trans (bd w hw))
    have em:=damped_factor wgt gap (-z) d (fun w hw=>by
      refine (abs_sub ..).trans ?_
      simpa only [Complex.neg_re,neg_mul,abs_neg] using bd w hw)
    rw [Complex.neg_im,neg_sq] at em
    exact max_le (ep.trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) prod
        (exp_nonneg _) (mag_pos ..).le))
      (em.trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) prod
        (exp_nonneg _) (mag_pos ..).le))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_nonneg _))
    rw [G,Complex.norm_exp,←exp_add,core,Complex.sub_re,Complex.div_ofNat_re,sq,Complex.mul_re]
    have h:=mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) (exp (-4)*c))
      (le_min zero_le_one (sq_nonneg z.im))
    unfold decay;apply exp_le_exp.mpr
    linarith only [h,min_le_right (1:ℝ) (z.im^2)]

def realScale (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) :=
  ∏i,mag ν (zRow a J x i) (dRow a t J x i)

theorem scale_contract (wgt:weightClass ν B) {c:ℝ} (gap:ScalarGap ν c)
    (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p)
    (I:Finset (Fin n))
    (bd:∀i ∈ I, ∀w:ℝ,|w|≤B→|(zRow a J x i).re*w|+|(dRow a t J x i).re*w^2|≤2) :
    scale ν a t J x ≤ realScale ν a t J x *
      exp (-(decay c)*(∑i ∈ I,min 1 ((zRow a J x i).im^2))) := by
  classical
  let z:=zRow a J x
  let d:=dRow a t J x
  let g:=fun i=>-(decay c)*min 1 ((z i).im^2)
  have q(i):component ν (z i) (d i) ≤ mag ν (z i) (d i)*exp (if i∈I then g i else 0):=by
    by_cases h:i∈I
    · rw [if_pos h];exact component_damp wgt gap _ _ (bd i h)
    · rw [if_neg h,Real.exp_zero,mul_one];exact component_le wgt _ _
  have pr:=prod_le_prod (s:=univ)
    (fun i _=>(norm_nonneg _).trans (le_max_right _ _)) (fun i _=>q i)
  rw [prod_mul_distrib,←Real.exp_sum,←sum_filter,filter_mem_eq_inter,Finset.univ_inter] at pr
  rw [mul_sum]
  exact pr

def contour (θ y:Vec k):Fin k→ℂ:=fun j=>waveArgument (θ j) (y j)

theorem proj_eq (θ y:Vec k) (J:Fin k→Fin p) (x:Rows n p) (i:Fin n):
    (zRow (contour θ y) J x i).re=project (centeredDesign J x) θ i ∧
    (zRow (contour θ y) J x i).im=project (centeredDesign J x) y i:=by
  simp [zRow,linearWave,project,contour,waveArgument,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im,mul_comm]

theorem realScale_eq (ν:ProbabilityMeasure ℝ) (θ y:Vec k) (t:ℝ)
    (J:Fin k→Fin p) (x:Rows n p) :
    realScale ν (contour θ y) t J x = realScale ν (contour θ 0) t J x := by
  unfold realScale
  apply prod_congr rfl;intro i _
  have q(v:Vec k):(dRow (contour θ v) t J x i).re=
      ∑j,θ j*t/2*(centeredDesign J x i j)^2:=by
    simp [dRow,quadraticWave,contour,waveArgument,Complex.re_sum,Complex.mul_re,
      Complex.mul_im,←Complex.ofReal_pow,Complex.div_ofNat_re]
  simp only [mag,mg,tilt,Complex.neg_re,(proj_eq θ y J x i).1,(proj_eq θ 0 J x i).1,q]

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 28. Scaling the active row projections -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ}

def Geometry (A:Rows n k) (I:Finset (Fin n)) (B T lam:ℝ) :=
  (∀v,energy v≤T^2→∀i∈I,|project A v i| *(2*B)≤π ∧ (project A v i)^2≤1) ∧
  (∀v,lam*energy v≤∑i ∈ I,(project A v i)^2)

def stretch (r:ℝ) (v:Vec k):Vec k:=fun j=>r*v j
theorem e_scale (r:ℝ) (v:Vec k):energy (stretch r v)=r^2*energy v:=by
  simp only [energy,stretch,mul_pow,←mul_sum]

theorem p_scale (A:Rows n k) (i:Fin n) (r:ℝ) (v:Vec k):
    project A (stretch r v) i=r*project A v i:=by
  simp only [project,stretch,mul_sum]
  apply sum_congr rfl;intro j _;ring

theorem e_non (v:Vec k):0≤energy v:=sum_nonneg fun _ _=>sq_nonneg _
theorem radial (v:Vec k) {T:ℝ} (tp:0<T) :
    ∃r:ℝ,0≤r ∧ r≤1 ∧ energy (stretch r v)=min (T^2) (energy v):=by
  by_cases h:energy v≤T^2
  · exact ⟨1,zero_le_one,le_rfl,by rw [e_scale,min_eq_right h,one_pow,one_mul]⟩
  have ep:0<energy v:=(sq_pos_of_pos tp).trans (lt_of_not_ge h)
  refine ⟨T/√(energy v),by positivity,
    (div_le_one (sqrt_pos.mpr ep)).mpr ((le_sqrt tp.le ep.le).mpr (le_of_not_ge h)),?_⟩
  rw [e_scale,min_eq_left (le_of_not_ge h),div_pow,sq_sqrt ep.le]
  field_simp

theorem contract_energy {A:Rows n k} {I:Finset (Fin n)} {B T lam:ℝ}
    (g:Geometry A I B T lam) (tp:0<T) (v:Vec k):
    lam*min (T^2) (energy v) ≤ ∑i ∈ I,min 1 ((project A v i)^2):=by
  obtain ⟨r,r0,r1,eq⟩:=radial v tp
  rw [←eq];refine (g.2 _).trans ?_
  apply sum_le_sum;intro i hi
  apply le_min (g.1 _ (eq.le.trans (min_le_left ..)) i hi).2
  rw [p_scale,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ r0 r1)

theorem row_cap {A:Rows n k} {I:Finset (Fin n)} {B T lam:ℝ}
    (g:Geometry A I B T lam) (tp:0<T) {i:Fin n} (hi:i∈I) (w:ℝ) (hw:|w|≤B) :
    T^2*(w^2*energy (A i))≤4:=by
  let e:=energy (A i)
  have en:0≤e:=e_non _
  by_cases h:e=0
  · change T^2*(w^2*e)≤4;rw [h];norm_num
  have ep:0<e:=lt_of_le_of_ne en (Ne.symm h)
  let r:=T/√e
  have re:energy (stretch r (A i))=T^2:=by
    rw [e_scale];change (T/√e)^2*e=T^2
    rw [div_pow,sq_sqrt en];field_simp
  have p:= (g.1 _ re.le i hi).1
  have id:project A (stretch r (A i)) i=T*√e:=by
    rw [p_scale]
    have u:project A (A i) i=e:=by simp only [project,e,energy,sq]
    rw [u]
    unfold r
    field_simp;rw [mul_assoc,←sq,sq_sqrt en]
  rw [id,abs_of_nonneg (by positivity)] at p
  have a:T*√e*|w|≤2:=by
    have b:=mul_le_mul_of_nonneg_left hw (show 0≤T*√e by positivity)
    linarith only [p,b,Real.pi_le_four]
  have z:=pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,mul_pow,sq_abs,sq_sqrt en] at z
  change T^2*(w^2*e)≤4
  linarith only [z]

theorem cap_at_real {A:Rows n k} {I:Finset (Fin n)} {B T lam:ℝ}
    (g:Geometry A I B T lam) (tp:0<T) {i:Fin n} (hi:i∈I) (w:ℝ) (hw:|w|≤B)
    (θ y:Vec k) (t:ℝ) (th:energy θ≤(T/2)^2) (ts:|t|≤T/2):
    |(linearWave (contour θ y) (A i)).re*w|+
      |(quadraticWave (contour θ y) t (A i)).re*w^2|≤2:=by
  have h:=row_cap g tp hi w hw
  have q:(quadraticWave (contour θ y) t (A i)).re=∑j,θ j*t/2*(A i j)^2:=by
    simp [quadraticWave,contour,waveArgument,Complex.re_sum,Complex.mul_re,Complex.mul_im,
      ←Complex.ofReal_pow,Complex.div_ofNat_re]
  have z:(linearWave (contour θ y) (A i)).re=∑j,θ j*A i j:=by
    simp [linearWave,contour,waveArgument,Complex.re_sum,Complex.mul_re]
  rw [z,q]
  have l:|(∑j,θ j*A i j)*w|≤1:=by
    apply abs_le_of_sq_le_sq _ zero_le_one
    rw [mul_pow]
    have e:(∑j,θ j*A i j)^2≤(T/2)^2*energy (A i):=
      (sum_mul_sq_le_sq_mul_sq univ θ (A i)).trans (mul_le_mul_of_nonneg_right th (e_non _))
    linarith only [h,mul_le_mul_of_nonneg_right e (sq_nonneg w)]
  have v:|∑j,θ j*t/2*(A i j)^2|≤T^2/8*energy (A i):=by
    refine (abs_sum_le_sum_abs ..).trans ?_
    unfold energy;rw [mul_sum];apply sum_le_sum;intro j _
    have e:|θ j|≤T/2:=by
      apply abs_le_of_sq_le_sq _ (by positivity)
      exact (single_le_sum (f:=fun l=>θ l^2) (fun l _=>sq_nonneg _) (mem_univ j)).trans th
    rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (A i j)),abs_of_pos (by norm_num: (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (mul_le_mul e ts (abs_nonneg _) (by positivity))
        (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)) (sq_nonneg _)
  rw [abs_mul (∑j,θ j*t/2*(A i j)^2),abs_of_nonneg (sq_nonneg w)]
  linarith only [l,h,mul_le_mul_of_nonneg_right v (sq_nonneg w)]

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 29. Exponential decay up to the frequency scale and beyond -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open WildOrthantGeometry (bil)
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem pop_phase (θ y:Vec k) (t:ℝ) (R:Table k):
    (quad (contour θ y) t R).re =
    (quad (contour θ 0) t R).re - bil R y y/2 := by
  have a:(∑j,∑l,(contour θ y j*contour θ y l*(R j l:ℂ)).re) =
      (∑j,∑l,(contour θ 0 j*contour θ 0 l*(R j l:ℂ)).re) - bil R y y:=by
    unfold bil
    rw [←sum_sub_distrib];apply sum_congr rfl; intro j _
    rw [←sum_sub_distrib];apply sum_congr rfl; intro l _
    simp [contour,waveArgument,Complex.mul_re,Complex.mul_im];ring
  have b(v:Vec k)(j:Fin k):
      (contour θ v j*(t:ℂ)/2*(R j j:ℂ)).re=θ j*t/2*R j j:=by
    simp [contour,waveArgument,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re]
  simp only [quad,Complex.sub_re,Complex.div_ofNat_re,Complex.re_sum,b,a]
  ring

theorem correction_eq (θ y:Vec k) (t:ℝ) :
    ‖Complex.exp (correction (contour θ y) t)‖=
    ‖Complex.exp (correction (contour θ 0) t)‖ := by
  simp [correction,contour,waveArgument,Complex.norm_exp,Complex.re_sum,
    Complex.div_ofNat_re,Complex.mul_re,Complex.mul_im]

def mass (ν:ProbabilityMeasure ℝ) (θ:Vec k) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p):=
  max (realScale ν (contour θ 0) t J x) ‖Complex.exp (quad (contour θ 0) t R)‖

def fade (c κ T:ℝ) (y:Vec k):=exp (-(decay c)*(κ/8*min (T^2) (energy y)))

theorem fourier_envelope {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (wgt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:ScalarGap ν c) (J:Fin k↪Fin p)
    (x:Rows n p) (θ y:Vec k) (t:ℝ) {I:Finset (Fin n)} {T:ℝ}
    (g:Geometry (centeredDesign J x) I B T (κ/8)) (tp:0<T)
    (th:energy θ≤(T/2)^2) (ts:|t|≤T/2) :
    envelope ν (contour θ y) t (pop J P) J x ≤ mass ν θ t (pop J P) J x * fade c κ T y := by
  have dp:0<decay c:=lt_min (by norm_num) (by positivity)
  have du:decay c ≤ 1/2:=min_le_left ..
  have ef:0≤fade c κ T y:=exp_nonneg _
  apply max_le
  · have h:=scale_contract wgt gap (contour θ y) t J x I
      (fun _ hi w hw=>cap_at_real g tp hi w hw θ y t th ts)
    simp_rw [(fun i=>(proj_eq θ y J x i).2),realScale_eq ν θ y] at h
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) ef))
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (contract_energy g tp y) (neg_nonpos.mpr dp.le)))
      (prod_nonneg fun _ _=>(mag_pos ..).le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ef)
    rw [Complex.norm_exp,Complex.norm_exp,fade,←exp_add,pop_phase]
    apply exp_le_exp.mpr
    have b:κ*energy y≤bil (pop J P) y y:=(population_block_spectrum P data J y).1
    have q:=mul_le_mul du (mul_le_mul_of_nonneg_left
      (min_le_right (T^2) (energy y)) (show 0≤κ/8 by positivity))
      (mul_nonneg (by positivity) (le_min (sq_nonneg _) (e_non y))) (by norm_num)
    linarith only [q,b,mul_nonneg kp.le (e_non y)]

def levelMass (ν:ProbabilityMeasure ℝ) (θ:Vec k) (t:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :=
  ‖Complex.exp (correction (contour θ 0) t)‖ * mass ν θ t R J x

theorem damped_expansion [NeZero n] {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (wgt:weightClass ν B) (bn:0≤B) (kp:0<κ) (cp:0<c) (gap:ScalarGap ν c)
    (J:Fin k↪Fin p) (x:Rows n p) (θ y:Vec k) (t:ℝ) {I:Finset (Fin n)} {T:ℝ}
    (g:Geometry (centeredDesign J x) I B T (κ/8)) (tp:0<T)
    (th:energy θ≤(T/2)^2) (ts:|t|≤T/2) {V:ℝ}
    (bd:(B+1)*tangentRadius (contour θ y) t ≤ V) :
    ‖tangentCF ν (contour θ y) t J x - response (contour θ y) t (pop J P) J x‖ ≤
      levelMass ν θ t (pop J P) J x * fade c κ T y * width V (pop J P) J x := by
  have w:=relative_expansion wgt bn data J (contour θ y) t x bd
  rw [correction_eq] at w
  unfold levelMass;rw [mul_assoc ‖_‖]
  exact w.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fourier_envelope data wgt kp cp gap J x θ y t g tp th ts)
      (norm_nonneg _)) (width_nn ..))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 30. A common exceptional set for all retained blocks -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n p k:ℕ} {P:ProbabilityMeasure (Vec p)} {ν:ProbabilityMeasure ℝ}
    {B M κ U c d A:ℝ}

theorem design_ok [NeZero n] [NeZero p] (x:Rows n p)
    (good:x∉originalLinearBandBad M κ B c A 0)
    (J:Fin k↪Fin p) (hk:k∈Finset.Icc 1 (truncOrder (rate n p)))
    (keep:∀j,x∉omittedColumn c (J j)):
    Geometry (centeredDesign J x) (activeRows J (A*(k:ℝ)^2) x) B (retFreq n k A B) (κ/8) := by
  let D:=logSize n p
  let m:=truncOrder (rate n p)
  let mid:=c*√n/((m:ℝ)*√D)
  let top:=c*√n/√D
  let q:=√D/√n
  let dc:=M/mid^3+4*q+top/(n:ℝ)
  let I:=activeRows J (A*(k:ℝ)^2) x
  let s:=retBand n k A B κ top mid dc (∑j:Fin k,|(0:Vec k) j|)
  have h:bandConditions B (centeredDesign J x) (alignedCore mid J x) 0 s I:=by
    by_contra fail
    apply good
    exact Or.inl ⟨k,hk,J,keep,0,by simp [energy],fail⟩
  exact h.2.2.2.2.2.2.2.2.2

theorem freq_pos [NeZero n] (ap:0<A) (bn:0≤B) :
    0<retFreq n k A B:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  unfold retFreq retFreqScale;positivity

theorem keep_scale [NeZero n] [NeZero p] (data:dataClass P M κ U) (kp:0<κ)
    (wgt:weightClass ν B) (bn:0≤B) (ap:0<A) (dp:0<d) (gap:ScalarGap ν d)
    (x:Rows n p) (good:x∉originalLinearBandBad M κ B c A 0)
    (J:Fin k↪Fin p) (hk:k∈Finset.Icc 1 (truncOrder (rate n p)))
    (keep:∀j,x∉omittedColumn c (J j))
    (θ y:Vec k) (t:ℝ) (th:energy θ≤(retFreq n k A B/2)^2) (ts:|t|≤retFreq n k A B/2):
    let a:=contour θ y
    let R:=pop J P
    let T:=retFreq n k A B
    ‖tangentCF ν a t J x-response a t R J x‖ ≤
      levelMass ν θ t R J x * fade d κ T y * width ((B+1)*tangentRadius a t) R J x :=
  damped_expansion data wgt bn kp dp gap J x θ y t (design_ok x good J hk keep)
    (freq_pos ap bn) th ts le_rfl

/-- No truncation of the imaginary frequencies. The real tilt and
    the threshold both range over a growing ball. The same set E
    works simultaneously for every block and every choice of cutoffs. -/
theorem uniform_damping (kp:0<κ) (cp:0<c) (cu:c≤1)
    (wgt:weightClass ν B) (bn:0≤B) (ac:(ν:Measure ℝ)≪volume) :
    ∃A d L:ℝ,0<A ∧ 0<d ∧ 0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U →
    ∃E:Set (Rows n p), (sample P n).real E≤L*rate n p^2 ∧
    ∀x∉E, ∀k∈Finset.Icc 1 (truncOrder (rate n p)), ∀J:Fin k↪Fin p,
    (∀j,x∉omittedColumn c (J j)) →
    let T:=retFreq n k A B
    let R:=pop J P
    ∀(θ y:Vec k) (t:ℝ), energy θ≤(T/2)^2 → |t|≤T/2 →
    let a:=contour θ y
    ‖tangentCF ν a t J x-response a t R J x‖ ≤
      levelMass ν θ t R J x * fade d κ T y * width ((B+1)*tangentRadius a t) R J x := by
  obtain ⟨d,dp,gap⟩:=gap_of_density ac
  obtain ⟨A,S,δ,ap,sp,rp,_,ex⟩:=band_exception (M:=M) (K:=U) kp cp cu bn (le_refl 0)
  refine ⟨A,d,S+1/δ^2,ap,dp,by positivity,?_⟩
  intro n p _ _ P data
  by_cases small:rate n p ≤ δ
  · refine ⟨originalLinearBandBad M κ B c A 0,
      (ex n p P data small).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)),?_⟩
    intro x good k hk J keep
    exact keep_scale data kp wgt bn ap dp gap x good J hk keep
  · refine ⟨Set.univ,?_,fun x hx=>False.elim (hx (Set.mem_univ x))⟩
    rw [measureReal_univ_eq_one]
    have e:=pow_le_pow_left₀ rp.le (le_of_not_ge small) 2
    have f:1≤1/δ^2*rate n p^2:=by rw [one_div,inv_mul_eq_div];exact (one_le_div (by positivity)).mpr e
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left sp.le) (sq_nonneg _))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 31. Polynomial dependence on block size -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {k:ℕ} {V M L A:ℝ}
theorem cost_non (k:ℕ) (V L A:ℝ) (mn:0≤M) : 0≤cost k V M L A:=by
  have := fourth_nn k V
  unfold cost varC
  positivity

theorem cost_power (k:ℕ) (V L A:ℝ) (mn:0≤M) {q:ℝ}
    (q1:1≤q) (b:(k:ℝ)≤q) :
    cost k (V*q) M L A ≤ cost 1 V M L A *q^9:=by
  have q0:0≤q:=zero_le_one.trans q1
  have cn:=Kn
  have a4:fourthCoef k (V*q) ≤ fourthCoef 1 V *q^8:=by
    unfold fourthCoef;rw [Nat.cast_one]
    have h:K+K^2*((V*q)^2*(2*k)) ≤ (K+K^2*(V^2*(2*1)))*q^3:=by
      have s:=mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) q1) cn
      have r:=mul_le_mul_of_nonneg_left b (show 0≤K^2*V^2*2*q^2 by positivity)
      linarith only [s,r]
    have p0:=mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (show 0≤(V*q)^4 by positivity))
        (show (0:ℝ)≤16 by norm_num)) b (by positivity) (by positivity)
    exact p0.trans_eq (by ring)
  have s4:=mul_le_mul (mul_le_mul_of_nonneg_left a4 (show (0:ℝ)≤3 by norm_num))
    (mul_le_mul_of_nonneg_right b (show 0≤exp (2*L)*M by positivity)) (by positivity)
    (mul_nonneg (by norm_num) (mul_nonneg (fourth_nn ..) (by positivity)))
  have s2: (2+16*(V*q)^4)*(k*(k*varC M L A)) ≤
      (2+16*V^4)*varC M L A *q^9:=by
    have u:2+16*(V*q)^4≤(2+16*V^4)*q^4:=by linarith only [one_le_pow₀ (n:=4) q1]
    have nn:0≤varC M L A:=by unfold varC;positivity
    have step:=mul_le_mul u (mul_le_mul b
      (mul_le_mul_of_nonneg_right b nn) (by positivity) q0) (by positivity) (by positivity)
    apply step.trans
    exact (by ring : _=(2+16*V^4)*varC M L A*q^6).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by decide)) (by positivity))
  have s1:16*(V*q)^2*(k*varC 1 L A)≤16*V^2*varC 1 L A*q^9:=by
    have nn:0≤varC 1 L A:=by unfold varC;positivity
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b nn)
      (show 0≤16*(V*q)^2 by positivity)).trans
    exact (by ring : _=16*V^2*varC 1 L A*q^3).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by decide)) (by positivity))
  unfold cost
  simp only [Nat.cast_one,one_mul]
  linarith only [s4,s2,s1]

theorem cost_poly (k:ℕ) (V L A:ℝ) (mn:0≤M) :
    cost k (V*(1+k)) M L A ≤ cost 1 V M L A * (1+(k:ℝ))^9:=
  cost_power k V L A mn (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_add_of_nonneg_left zero_le_one)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 32. Summation with Gaussian intersection weights -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
variable {p k n h:ℕ} {P:ProbabilityMeasure (Vec p)}
    {M κ U η s V L z:ℝ} {A:Matrix (Fin p) (Fin p) ℝ}

def weight (A:Matrix (Fin p) (Fin p) ℝ) (s z:ℝ) (J:Finset (Fin p)) :=
  avg (fun b:Orient p=>(2*z)^J.card*upperIntersection (factor b A) J s)

theorem weight_nn (zn:0≤z) (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) (J:Finset (Fin p)):
    0≤weight A s z J:=by
  unfold weight avg
  exact div_nonneg (sum_nonneg fun _ _=>mul_nonneg (by positivity) measureReal_nonneg)
    (by positivity)

def sumBudget (U η z:ℝ) := exp (((1+(2*z)*2^9)^U-1)*(-log (η/2)))

theorem weight_power (h:ℕ) [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:curve A s∈Icc η (1-η)) :
    (∑J:Finset (Fin p),weight A s z J*(1+(J.card:ℝ))^h)≤exp (((1+(2*z)*2^h)^U-1)*(-log (η/2))):=by
  let f:=fun (J:Finset (Fin p)) (b:Orient p)=>(2*z)^J.card*
    (1+(J.card:ℝ))^h*upperIntersection (factor b A) J s
  have eq(J:Finset (Fin p)):weight A s z J*(1+(J.card:ℝ))^h=avg (f J):=by
    unfold weight;rw [mul_comm,←avg_mul]
    congr 1;funext b;unfold f;ring
  simp_rw [eq]
  rw [sum_avg]
  apply le_trans _ (avg_const p (exp (((1+(2*z)*2^h)^U-1)*(-log (η/2))))).le
  apply avg_le;intro b
  have hc:curve (factor b A) s∈Icc η (1-η):=by rwa [curve_eq]
  have e:=(Move.central_abs (factor b A) ep hc).1
  exact polynomial_intersection_sum (law b P) (factor b A) (rotated _ P data)
    (factor_ok _ fac) up (by positivity) (by positivity) e h

theorem weight_bound [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:curve A s∈Icc η (1-η)) :
    (∑J:Finset (Fin p),weight A s z J*(1+(J.card:ℝ))^9)≤sumBudget U η z:=
  weight_power 9 data fac up ep zn central

def allWidth (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s z V:ℝ) (x:Rows h p):=
  ∑ J:Finset (Fin p),weight A s z J *
    width (V*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) x

theorem weighted_charge [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:curve A s∈Icc η (1-η))
    (μ:Measure (Rows h p)) {D A₀:ℝ} (dn:0≤D) (mn:0≤M)
    (bd:∀J:Finset (Fin p),Charge μ
       (width (V*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J))
       (cost J.card (V*(1+J.card)) M L A₀*D)):
    Charge μ (allWidth n P A s z V) (sumBudget U η z*cost 1 V M L A₀*D) := by
  let F:=fun (J:Finset (Fin p)) x=>weight A s z J *
    width (V*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) (x:Rows h p)
  have h(J:Finset (Fin p)):= (bd J).mul (weight_nn zn A s J)
  change Charge μ (fun x=>∑J,F J x) _
  refine ⟨Finset.measurable_sum _ (fun j _=>(h j).meas),fun x=>sum_nonneg
    (fun j _=>(h j).nn x),integrable_finset_sum _ (fun j _=>(h j).int),?_⟩
  rw [integral_finset_sum _ (f:=F) (fun j _=>(h j).int)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weight_bound data fac up ep zn central)
      (cost_non 1 V L A₀ mn)) dn)
  rw [sum_mul,sum_mul];apply sum_le_sum;intro J _
  exact (h J).est.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (cost_poly J.card V L A₀ mn) dn) (weight_nn zn A s J)).trans_eq (by ring))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 33. Mean under all required sampling tilts -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
variable {p k n h l:ℕ} {P:ProbabilityMeasure (Vec p)}
    {M κ U η s V L z:ℝ} {A:Matrix (Fin p) (Fin p) ℝ}

def totalCost (M U η z V:ℝ) :=
  let S:=gaussianSaddleCap (η/2)
  sumBudget U η z*(cost 1 V M 0 0+cost 1 V M S S)

theorem total_nn_cost (mn:0≤M) (U η z V:ℝ) : 0≤totalCost M U η z V:=
  mul_nonneg (exp_nonneg _) (add_nonneg (cost_non _ _ _ _ mn) (cost_non _ _ _ _ mn))

theorem total_estimate [NeZero p] [NeZero h] [NeZero n] (bal:n≤3*h) (data:dataClass P M κ U)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (eu:η<1/2) (zn:0≤z) (central:curve A s∈Icc η (1-η))
    (mn:0≤M) (V:ℝ):
    let D:=logSize n p
    let r:=rate n p
    let b:=totalCost M U η z V
    let f:=allWidth n P A s z V (h:=h)
    Charge (sample P h) f (b*r^2) ∧
    ∀j:Fin p,Charge (tiltedRows P h (s/√n) (1*√n/√D) j) f (b*r^2):=by
  intro D r b f
  have hp:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one _ _)
  let S:=gaussianSaddleCap (η/2)
  have sn:0≤S:=sqrt_nonneg _
  have un:0≤sumBudget U η z:=exp_nonneg _
  have promote(μ:Measure (Rows h p)) (L a:ℝ) (le:cost 1 V M L a≤cost 1 V M 0 0+cost 1 V M S S)
      (q:Charge μ f (sumBudget U η z*cost 1 V M L a*r^2)) :
      Charge μ f (b*r^2):=
    ⟨q.meas,q.nn,q.int,q.est.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le un)
      (sq_nonneg _))⟩
  constructor
  · apply promote _ 0 0 (le_add_of_nonneg_right (cost_non _ _ _ _ mn))
    exact weighted_charge data fac up ep zn central _ (sq_nonneg _) mn
      (fun J=>ordinary bal P data mn (coreIndex J) _)
  intro j
  have a:=Move.central_abs A ep central
  have l:|s|≤S*√D:=gaussian_central_absolute P A data fac (by positivity:0<η/2)
    (by linarith:η/2<1) a
  have c1:|s/√n|≤S*√D/√n:=by
    rw [abs_div,abs_of_pos (sqrt_pos.mpr hp)]
    exact div_le_div_of_nonneg_right l (by positivity)
  have c2:|s/√n| *(1*√n/√D)≤S:=by
    apply (mul_le_mul_of_nonneg_right c1 (by positivity:0≤1*√n/√D)).trans_eq
    field_simp
  apply promote _ S S (le_add_of_nonneg_left (cost_non _ _ _ _ mn))
  exact weighted_charge data fac up ep zn central _ (sq_nonneg _) mn
    (fun J=>under_tilt bal P data mn (by positivity) c2 c1 j (coreIndex J) _)

theorem split_total [NeZero h] [NeZero l] (zn:0≤z) (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (s V:ℝ) (x:Rows (h+l) p):
    let f:=fun {b:ℕ}=>allWidth (h+l) P A s z V (h:=b)
    f x ≤ f (halves h l x).1 + f (halves h l x).2 := by
  intro f
  dsimp only [f,allWidth]
  rw [←sum_add_distrib]
  apply sum_le_sum;intro J _
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (split_width _ _ _ _) (weight_nn zn A s J)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 34. A short interval around the central radius -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {p n h l:ℕ}

theorem summed_side {M U η u γ z:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (zn:0≤z) (V:ℝ):
    ∃C:ℝ,0<C ∧
    ∀{h l p:ℕ} [NeZero h] [NeZero l] [NeZero (h+l)] [NeZero p],
    h+l≤3*h → h+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    (sample P (h+l)).real {x|rootDim p* |OrdinaryWildThreeHalves.score x-s|≤
        allWidth (h+l) P A s z V x} ≤ C * rate (h+l) p^2 := by
  obtain ⟨L,lp,bnd⟩:=center up r0 r1 mn kp (by positivity:0<η/2) (by linarith:η/2<1) zero_lt_one
  let b:=totalCost M U η z V
  have bp:0≤b:=total_nn_cost mn _ _ _ _
  refine ⟨L*(6*b+1),by positivity,?_⟩
  intro h l p _ _ _ _ h1 h2 P κ A data gap fac s central
  let r:=rate (h+l) p
  let f:=fun {m:ℕ}=>allWidth (h+l) P A s z V (h:=m)
  let v:=1/rootDim p
  have pn:=root_pos p
  have vp:0<v:=one_div_pos.mpr pn
  have f₁:=total_estimate h1 data fac kp ep eu zn central mn V
  have f₂:=total_estimate h2 data fac kp ep eu zn central mn V
  have a:=Move.central_abs A ep central
  have c₁:=f₁.1.mul vp.le
  have c₂:=f₂.1.mul vp.le
  let d:=v*(b*r^2)+v*(b*r^2)
  have dn:0≤d:=by unfold d;positivity
  have q:=bnd h1 h2 P A data gap fac a.1 a.2 dn (fun y=>v*f y) (fun y=>v*f y)
    c₁.meas c₂.meas c₁.nn c₂.nn c₁.int c₂.int (add_le_add c₁.est c₂.est)
    (fun _ j=>by
       have q₁:=(f₁.2 j).mul vp.le
       have q₂:=(f₂.2 j).mul vp.le
       exact ⟨q₁.int,q₂.int,add_le_add q₁.est q₂.est⟩)
  apply le_trans (measureReal_mono ?_) (q.trans ?_)
  · intro x hx
    change rootDim p* |_|≤_ at hx
    change |OrdinaryWildThreeHalves.score x-s|≤v*f _+v*f _
    rw [←mul_add,show v=1/rootDim p from rfl,one_div,inv_mul_eq_div]
    exact (le_div_iff₀ pn).mpr ((mul_comm ..).le.trans (hx.trans (split_total zn P A s V x)))
  · have q':(1+sqrt (2*log p))*d≤6*b*r^2:=by
      refine (mul_le_mul_of_nonneg_right (root_comparison p) dn).trans_eq ?_
      dsimp [v,d];field_simp;ring
    exact (mul_le_mul_of_nonneg_left (add_le_add_right q' (r^2)) lp.le).trans_eq (by unfold r;ring)

theorem neg_corr (P:ProbabilityMeasure (Vec p)) (j l:Fin p) :
    WildCountSupport.Specification.correl (law (negs p) P) j l =
      WildCountSupport.Specification.correl P j l := by
  unfold WildCountSupport.Specification.correl law
  rw [ProbabilityMeasure.toMeasure_map,integral_map (reflect_meas _).aemeasurable
    (by apply Measurable.aestronglyMeasurable;fun_prop)]
  simp [negs,reflect,pm]

theorem neg_total (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s z V:ℝ) (x:Rows n p) :
    allWidth n (law (negs p) P) A s z V (rows (negs p) x) =
      allWidth n P A s z V x:=by
  have eq {k:ℕ}(J:Fin k→Fin p):pop J (law (negs p) P)=pop J P:=
    funext fun i=>funext fun j=>neg_corr P _ _
  simp only [allWidth,width,eq,blockFourth,total,Pi.sub_apply,raw,rows,reflect,negs,pm,Bool.false_eq_true,
    if_false,neg_one_mul,neg_mul_neg,show ∀a:ℝ,(-a)^4=a^4 by intro a;ring,
    av,energy,sum_neg_distrib,neg_div,neg_sq]

/-- Gaussian-intersection-weighted widths for all subsets.
    This controls a strip at the fixed central Gaussian reference. -/
theorem summed_strip {M U η u γ z:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (zn:0≤z) (V:ℝ):
    ∃C:ℝ,0<C ∧
    ∀{h l p:ℕ} [NeZero h] [NeZero l] [NeZero (h+l)] [NeZero p],
    h+l≤3*h → h+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    (sample P (h+l)).real {x|rootDim p* |maximum .absolute x-s|≤
        allWidth (h+l) P A s z V x} ≤ C * rate (h+l) p^2 := by
  obtain ⟨L,lp,bnd⟩:=summed_side up r0 r1 mn kp ep eu zn V
  refine ⟨2*L,by positivity,?_⟩
  intro h l p _ _ _ _ h1 h2 P κ A data gap fac s central
  let b:=negs p
  let E:=fun Q:ProbabilityMeasure (Vec p)=>{x:Rows (h+l) p|
    rootDim p* |OrdinaryWildThreeHalves.score x-s|≤allWidth (h+l) Q A s z V x}
  have incl:{x:Rows (h+l) p | rootDim p* |maximum .absolute x-s|≤allWidth (h+l) P A s z V x}
      ⊆ E P ∪ rows b ⁻¹' E (law b P):=by
    intro x hx
    change rootDim p* |maximum .absolute x-s|≤_ at hx
    rcases either_max x with ll|rr
    · rw [ll] at hx;exact Or.inl hx
    · right;rw [rr] at hx
      change rootDim p* |OrdinaryWildThreeHalves.score (rows b x)-s|≤_
      simpa only [b,neg_total] using hx
  have hP:=bnd h1 h2 P A data gap fac s central
  have hQ:=bnd h1 h2 (law b P) A (rotated b P data) (rotate_gap b gap)
    (fun i j=>(fac i j).trans (neg_corr P i j).symm) s central
  have pull:(sample P (h+l)).real (rows b ⁻¹' E (law b P))≤(sample (law b P) (h+l)).real (E (law b P)):=
    ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law b P (h+l)).measure_preimage_le _)
  exact ((measureReal_mono incl).trans (measureReal_union_le ..)).trans
    ((add_le_add hP (pull.trans hQ)).trans_eq (by ring))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 35. Reflections of the fitted design -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {p n k:ℕ}

theorem flip_coord (s:Orient p) (J:Fin k→Fin p) (x:Rows n p) (i:Fin n) (j:Fin k):
    centeredDesign J (rows s x) i j=pm (s (J j))*centeredDesign J x i j:=by
  simp only [centeredDesign,rows,reflect,←mul_sum];ring

theorem flipped_geometry (s:Orient p) (J:Fin k→Fin p) (x:Rows n p)
    {I:Finset (Fin n)} {B T lam:ℝ}
    (g:Geometry (centeredDesign J x) I B T lam):
    Geometry (centeredDesign J (rows s x)) I B T lam := by
  let f:=reflect (restrictTo s J)
  have e(v:Vec k):energy (f v)=energy v:=by simp only [energy,f,reflect,mul_pow,pm_sq,one_mul]
  have r(v:Vec k):project (centeredDesign J (rows s x)) v =project (centeredDesign J x) (f v):=by
    funext i
    unfold project;apply sum_congr rfl;intro j _
    rw [flip_coord];dsimp only [f,reflect,restrictTo];ring
  constructor
  · intro v hv;rw [r];exact g.1 _ ((e v).le.trans hv)
  · intro v;rw [r,←e v];exact g.2 _

theorem flip_width (s:Orient p) (J:Fin k→Fin p) (x:Rows n p) (P:ProbabilityMeasure (Vec p)) (V:ℝ):
    width V (pop J (law s P)) J (rows s x)=width V (pop J P) J x:=by
  let q:=fun i j=>pm (s (J i))*pm (s (J j))
  have h(i j:Fin k):pop J (law s P) i j=q i j *pop J P i j:=by
    unfold pop law
    rw [ProbabilityMeasure.toMeasure_map,integral_map (reflect_meas s).aemeasurable
      (by apply Measurable.aestronglyMeasurable;fun_prop),←integral_const_mul]
    apply integral_congr_ae;filter_upwards with y
    unfold reflect q;ring
  have e(i j:Fin k):raw J (rows s x) i j=q i j*raw J x i j:=by
    unfold raw;rw [←mul_div_assoc,mul_sum]
    congr 1;apply sum_congr rfl;intro l _
    unfold rows reflect q;ring
  have w(i:Fin k):av J (rows s x) i=pm (s (J i))*av J x i:=by
    simp only [av,rows,reflect,←mul_sum,mul_div_assoc]
  have r(i j:Fin k):q i j ^2=1:=by simp [q,mul_pow]
  simp only [width,energy,total,Pi.sub_apply,h,e,w,←mul_sub,mul_pow,r,pm_sq,one_mul]
  simp only [blockFourth,rows,reflect,mul_pow,pm_four,one_mul]

theorem width_mono (R:Table k) (J:Fin k→Fin p) (x:Rows n p) {u v:ℝ} (un:0≤u) (le:u≤v):
    width u R J x ≤ width v R J x := by
  have vn:=un.trans le
  have a:=Kn
  have b:=total_nn (raw J x-R)
  have e:=e_non (av J x)
  have f:=block_nn J x
  unfold width fourthCoef
  gcongr

theorem level_pos (ν:ProbabilityMeasure ℝ) (θ:Vec k) (t:ℝ) (R:Table k)
    (J:Fin k→Fin p) (x:Rows n p) :
    0<levelMass ν θ t R J x:=by
  unfold levelMass mass
  exact mul_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _))
    (lt_of_lt_of_le (norm_pos_iff.mpr (Complex.exp_ne_zero _)) (le_max_right ..))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 36. A supremum over all admissible cutoff and tilt choices -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k p:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U B c d A:ℝ} {ν:ProbabilityMeasure ℝ}

def normalized (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (d κ T:ℝ)
    (J:Fin k→Fin p) (x:Rows n p) (θ y:Vec k) (t:ℝ):ℝ :=
  let a:=contour θ y
  let R:=pop J P
  ‖tangentCF ν a t J x-response a t R J x‖/
    (levelMass ν θ t R J x*fade d κ T y)

/-- The upper bound also allows a free rescaling of the frequency window.
    All real shifts and all t in the indicated band are included. -/
def region (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (d κ T B V:ℝ)
    (J:Fin k→Fin p) (x:Rows n p) : Set ℝ :=
  {r|r=0 ∨ ∃(s:Orient p) (θ y:Vec k) (t:ℝ), energy θ≤(T/2)^2 ∧ |t|≤T/2 ∧
     (B+1)*tangentRadius (contour θ y) t≤V ∧
     r=normalized ν (law s P) d κ T J (rows s x) θ y t}

theorem region_bound [NeZero n] [NeZero p] (data:dataClass P M κ U) (kp:0<κ)
    (wgt:weightClass ν B) (bn:0≤B) (ap:0<A) (dp:0<d) (gap:ScalarGap ν d)
    (x:Rows n p) (good:x∉originalLinearBandBad M κ B c A 0)
    (J:Fin k↪Fin p) (hk:k∈Finset.Icc 1 (truncOrder (rate n p)))
    (keep:∀j,x∉omittedColumn c (J j)) (V:ℝ):
    ∀r∈region ν P d κ (retFreq n k A B) B V J x, r≤width V (pop J P) J x:=by
  rintro r (rfl|⟨s,θ,y,t,th,ts,bd,rfl⟩)
  · exact width_nn ..
  have g:=flipped_geometry s J x (design_ok x good J hk keep)
  have h:=damped_expansion (rotated s P data) wgt bn kp dp gap J (rows s x) θ y t g
    (freq_pos ap bn) th ts bd
  rw [flip_width,mul_comm (_ * fade _ _ _ _) _] at h
  exact (div_le_iff₀ (mul_pos (level_pos ..) (exp_pos _))).mpr h

open scoped Classical in
def peak (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (d κ A B c V:ℝ)
    (J:Finset (Fin p)) (x:Rows n p) :=
  if (J.card∈Finset.Icc 1 (truncOrder (rate n p)) ∧ ∀j,x∉omittedColumn c (coreIndex J j)) then
    sSup (region ν P d κ (retFreq n J.card A B) B
      (V*(1+J.card)*√(logSize n p)) (coreIndex J) x)
  else 0

theorem peak_bounds [NeZero n] [NeZero p] (data:dataClass P M κ U) (kp:0<κ)
    (wgt:weightClass ν B) (bn:0≤B) (ap:0<A) (dp:0<d) (gap:ScalarGap ν d)
    (x:Rows n p) (good:x∉originalLinearBandBad M κ B c A 0) (V:ℝ)
    (J:Finset (Fin p)):
    let r:=peak ν P d κ A B c V J x
    let J₀:=coreIndex J
    let v:=V*(1+J.card)*√(logSize n p)
    let T:=retFreq n J.card A B
    r ≤ width v (pop J₀ P) J₀ x ∧
    (J.card∈Finset.Icc 1 (truncOrder (rate n p)) →
      (∀j,x∉omittedColumn c (J₀ j)) → ∀b∈region ν P d κ T B v J₀ x,b≤r) := by
  classical
  intro r J₀ v T
  let e:Fin J.card↪Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  unfold r peak
  split_ifs with h
  · have a:=region_bound data kp wgt bn ap dp gap x good e h.1 h.2 v
    have ne:(region ν P d κ T B v J₀ x).Nonempty:=⟨0,Or.inl rfl⟩
    exact ⟨csSup_le ne a,fun _ _ _ hb=>le_csSup ⟨_,a⟩ hb⟩
  exact ⟨width_nn ..,fun hk keep=>False.elim (h ⟨hk,keep⟩)⟩

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 37. Weighted sum of normalized errors on the retained subsets -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (Parameters Data curve)
open SelfNormalized.Experiments (maximum)
variable {n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z c:ℝ}

def peakSum (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (d κ R B c V s z:ℝ) (x:Rows n p) :=
  ∑J:Finset (Fin p),weight A s z J * peak ν P d κ R B c V J x

theorem cost_all (h:Parameters ν B η β M κ U u γ) (zn:0≤z) (V:ℝ):
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    (sample P n).real {x|FineStrip.boundary s x≤allWidth n P A s z V x} ≤ L * rate n p^2 := by
  obtain ⟨L,lp,b⟩:=summed_strip h.freq_pos h.gap_lo h.gap_hi h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt zn V
  refine ⟨L+1,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  by_cases nn:2≤n
  · let a:=n/2
    let l:=n-a
    have al:a+l=n:=by unfold l a;omega
    haveI:NeZero a:=⟨by unfold a;omega⟩
    haveI:NeZero l:=⟨by unfold l a;omega⟩
    haveI:NeZero (a+l):=⟨by omega⟩
    have e:=b (h:=a) (l:=l) (by unfold l a;omega) (by unfold l a;omega) P A
      (Move.design data) (single_gap zero_lt_one data) fac s central
    rw [al] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  · have z0:(1:ℝ)≤rate n p^2:=by
      rw [rate_sq]
      have eq:(n:ℝ)=1:=by exact_mod_cast (show n=1 by have := NeZero.pos n;omega)
      rw [eq,div_one];exact one_le_pow₀ (logSize_ge_one ..)
    exact (measureReal_le_one).trans (z0.trans (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_left lp.le)))

/-- Uniform in the dimension and all retained blocks. The sum here is
    a sum of normalized Fourier errors with Gaussian intersection weights.
    The Gaussian reference s is fixed before the sample is drawn. -/
theorem peak_crossing (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1)
    (zn:0≤z) (V:ℝ):
    ∃R d L:ℝ,0<R ∧ 0<d ∧ 0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∃E:Set (Rows n p), (sample P n).real E≤L*rate n p^2 ∧
    ∀x∉E,
      peakSum ν P A d κ R B c V s z x < FineStrip.boundary s x ∧
      ∀J:Finset (Fin p),J.card∈Finset.Icc 1 (truncOrder (rate n p)) →
        (∀j,x∉omittedColumn c (coreIndex J j)) →
        ∀r∈region ν P d κ (retFreq n J.card R B) B (V*(1+J.card)*√(logSize n p))
          (coreIndex J) x, r≤peak ν P d κ R B c V J x := by
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn:0≤B:=by
    obtain ⟨x,hx⟩:=w.2.1.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨d,dp,g⟩:=gap_of_density w.1
  obtain ⟨R,S,δ,rp,sp,tp,_,ex⟩:=band_exception (M:=M) (K:=U) h.lower cp cu bn (le_refl 0)
  obtain ⟨F,fp,cc⟩:=cost_all h zn V
  refine ⟨R,d,S+F+1/δ^2,rp,dp,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  by_cases sm:rate n p≤δ
  · let E:=originalLinearBandBad (n:=n) (p:=p) M κ B c R 0
    let Z:Set (Rows n p):={x|FineStrip.boundary s x≤allWidth n P A s z V x}
    have e:=(measureReal_union_le (μ:=sample P n) E Z).trans
      (add_le_add (ex n p P (Move.design data) sm) (cc n p P A data fac s central))
    rw [←add_mul] at e
    refine ⟨E∪Z,e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) (sq_nonneg _)),?_⟩
    intro x hx
    have p0:=peak_bounds (Move.design data) h.lower wt bn rp dp g x
      (c:=c) (fun he=>hx (Or.inl he)) V
    refine ⟨lt_of_le_of_lt ?_ (not_le.mp (show ¬FineStrip.boundary s x≤allWidth n P A s z V x
      from fun i=>hx (Or.inr i))),fun J=>(p0 J).2⟩
    exact sum_le_sum fun J _=>mul_le_mul_of_nonneg_left (p0 J).1 (weight_nn zn A s J)
  · refine ⟨Set.univ,?_,fun x hx=>False.elim (hx (Set.mem_univ x))⟩
    rw [measureReal_univ_eq_one]
    have e:=pow_le_pow_left₀ tp.le (le_of_not_ge sm) 2
    have f:1≤1/δ^2*rate n p^2:=by rw [one_div,inv_mul_eq_div];exact (one_le_div (by positivity)).mpr e
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 38. The unnormalized Fourier estimate on every subset -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (Parameters Data curve)
variable {p k n:ℕ} {P:ProbabilityMeasure (Vec p)} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z:ℝ}

def discrepancy (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p)
    (x:Rows n p) (b:Orient p) (a:Fin k→ℂ) (t:ℝ) :=
  ‖tangentCF ν a t J (rows b x) - response a t (pop J (law b P)) J (rows b x)‖

def errors (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (B V:ℝ)
    (J:Finset (Fin p)) (x:Rows n p):Set ℝ :=
  {r|r=0 ∨ ∃(b:Orient p) (a:Fin J.card→ℂ) (t:ℝ), (∀j,(a j).re=0) ∧
     (B+1)*tangentRadius a t≤V*(1+J.card)*√(logSize n p) ∧
     r=discrepancy ν P (coreIndex J) x b a t}

theorem errors_le [NeZero n] (data:dataClass P M κ U) (wgt:weightClass ν B) (bn:0≤B)
    (V:ℝ) (J:Finset (Fin p)) (x:Rows n p):
    ∀r∈errors ν P B V J x,
      r ≤ width (V*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) x:=by
  rintro r (rfl|⟨b,a,t,ha,bd,rfl⟩)
  · exact width_nn ..
  have q:=fitted_expansion wgt bn (rotated b P data) (coreIndex J) ha t (rows b x) bd
  rw [flip_width] at q
  exact q

def errorSum (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (B V s z:ℝ) (x:Rows n p) :=
  ∑J:Finset (Fin p),weight A s z J * sSup (errors ν P B V J x)

/-- The actual undivided paired characteristic-function error.
    This version permits every subset of the coordinates. In particular,
    there are no deletions or centering exceptions in the Fourier estimate. -/
theorem all_subsets (h:Parameters ν B η β M κ U u γ) (zn:0≤z) (V:ℝ) :
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∃E:Set (Rows n p),MeasurableSet E ∧ (sample P n).real E≤L*(logSize n p^3/(n:ℝ)) ∧
    ∀x∉E, errorSum ν P A B V s z x < FineStrip.boundary s x ∧
      ∀J:Finset (Fin p), ∀r∈errors ν P B V J x,r≤sSup (errors ν P B V J x):=by
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn:0≤B:=by
    obtain ⟨x,hx⟩:=w.2.1.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨L,lp,b⟩:=cost_all h zn V
  refine ⟨L,lp,?_⟩
  intro n p _ _ P A data fac s central
  have c:=b n p P A data fac s central
  rw [rate_sq] at c
  let E:Set (Rows n p):={x|FineStrip.boundary s x≤allWidth n P A s z V x}
  have m:Measurable (allWidth n P A s z V (h:=n)):=
    (total_estimate (show n≤3*n by omega) (Move.design data) fac
      (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt zn central h.moment V).1.meas
  have me:MeasurableSet E:=measurableSet_le ((SelfNormalized.TwoRunLaws.absolute_max_measurable.sub_const s).abs.const_mul (rootDim p)) m
  refine ⟨E,me,c,?_⟩
  intro x hx
  have e:=fun J=>errors_le (Move.design data) wt bn V J x
  refine ⟨lt_of_le_of_lt ?_ (not_le.mp (show ¬FineStrip.boundary s x≤allWidth n P A s z V x from hx)),
    fun J r hr=>le_csSup ⟨_,e J⟩ hr⟩
  exact sum_le_sum fun J _=>mul_le_mul_of_nonneg_left (csSup_le
      (show (errors ν P B V J x).Nonempty from ⟨0,Or.inl rfl⟩) (e J)) (weight_nn zn A s J)

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 39. Dimension-independent summation for overlapping blocks -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k m p:ℕ} {P:ProbabilityMeasure (Vec p)}
    {ν:ProbabilityMeasure ℝ} {B M κ U V z s η:ℝ}

theorem cap_poly (k m:ℕ) {q:ℝ} (mn:0≤M) (q1:1≤q) (hk:(k:ℝ)≤q) (hm:(m:ℝ)≤q) :
    budgetCap k m M≤budgetCap 1 1 M*q^2:=by
  have kn:0≤(k:ℝ):=by positivity
  have mn':0≤(m:ℝ):=by positivity
  have a:=pow_le_pow_left₀ kn hk 2
  have b:=pow_le_pow_left₀ mn' hm 2
  unfold budgetCap;rw [Nat.cast_one]
  linarith only [a,one_le_pow₀ (n:=2) q1,
    mul_le_mul_of_nonneg_right a mn,mul_le_mul_of_nonneg_right b mn]

theorem joint_power (k m:ℕ) {q:ℝ} (mn:0≤M) (q1:1≤q) (hk:(k:ℝ)≤q) (hm:(m:ℝ)≤q)
    (V:ℝ) (vn:0≤V):
    jointCost k m (V*q) M ≤ jointCost 1 1 V M*q^10:=by
  let T:=budgetCap 1 1 M
  let S:=budgetCap k m M
  have q0:=zero_le_one.trans q1
  have sn:0≤S:=by unfold S budgetCap;positivity
  have tn:0≤T:=by unfold T budgetCap;positivity
  have b:S≤T*q^2:=cap_poly k m mn q1 hk hm
  have c0:=Cn
  let d:=tangentTaylorConstant 0
  have dn:0≤d:=by unfold d tangentTaylorConstant;positivity
  have a:=(cost_power k V 0 0 mn q1 hk).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ q1 (by decide : 9≤10)) (cost_non _ _ _ _ mn))
  have h1:(V*q)^2*C*(V*q)^2*S≤(V^2*C*V^2*T)*q^10:=by
    apply (mul_le_mul_of_nonneg_left b (show 0≤(V*q)^2*C*(V*q)^2 by positivity)).trans
    exact (by ring : _=(V^2*C*V^2*T)*q^6).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by decide)) (by positivity))
  have h2:(V*q)^2*C*(V*q)*S*(d*(V*q)^3*S) ≤ (V^2*C*V*T*(d*V^3*T))*q^10:=by
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_left b (show 0≤(V*q)^2*C*(V*q) by positivity))
      (mul_le_mul_of_nonneg_left b (show 0≤d*(V*q)^3 by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    ring
  exact (add_le_add a (add_le_add h1 h2)).trans_eq
    (by dsimp only [jointCost,T,d];ring)

theorem joint_non (k m:ℕ) (vn:0≤V) (mn:0≤M):0≤jointCost k m V M:=by
  have :=Cn
  have q:=cost_non k V 0 0 mn
  unfold jointCost budgetCap tangentTaylorConstant
  positivity

def powerPrice (U η z:ℝ) := exp (((1+(2*z)*2^10)^U-1)*(-log (η/2)))

open SelfNormalized.WildCube (curve)
theorem joint_sum [NeZero p] {A:Matrix (Fin p) (Fin p) ℝ} (data:dataClass P M κ U)
    (fac:∀i j:Fin p,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (zn:0≤z) (central:curve A s∈Icc η (1-η))
    (mn:0≤M) (vn:0≤V) (F:Finset (Fin p)→Finset (Fin p)→ℝ) {D:ℝ} (dn:0≤D)
    (bd:∀J I, F J I≤jointCost J.card I.card (V*((1+J.card)*(1+I.card))) M * D):
    (∑J,∑I,weight A s z J * weight A s z I * F J I) ≤
      (powerPrice U η z)^2*jointCost 1 1 V M*D :=by
  let w:=fun J:Finset (Fin p)=>weight A s z J*(1+(J.card:ℝ))^10
  have e:(∑J,w J)≤powerPrice U η z:=weight_power 10 data fac up ep zn central
  have en:0≤∑J,w J:=sum_nonneg fun _ _=>mul_nonneg (weight_nn zn _ _ _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ en e 2) (joint_non _ _ vn mn)) dn)
  rw [sq,sum_mul,sum_mul,sum_mul]
  apply sum_le_sum;intro J _
  rw [mul_sum,sum_mul,sum_mul]
  apply sum_le_sum;intro I _
  let q:=(1+(J.card:ℝ))*(1+(I.card:ℝ))
  have l:1≤1+(J.card:ℝ):=by simp
  have r:1≤1+(I.card:ℝ):=by simp
  have lq:1+(J.card:ℝ)≤q:=le_mul_of_one_le_right (by positivity) r
  have rq:1+(I.card:ℝ)≤q:=le_mul_of_one_le_left (by positivity) l
  have a:=joint_power J.card I.card mn (l.trans lq)
    ((le_add_of_nonneg_left zero_le_one).trans lq)
    ((le_add_of_nonneg_left zero_le_one).trans rq) V vn
  refine (mul_le_mul_of_nonneg_left ((bd J I).trans (mul_le_mul_of_nonneg_right a dn))
    (mul_nonneg (weight_nn zn A s J) (weight_nn zn A s I))).trans_eq ?_
  dsimp only [w,q];rw [mul_pow];ring

end OrdinaryWildThreeHalves.EvenFit
end
end

/-! ## 40. Signed estimate for all pairs of subsets -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve Parameters Data)
variable {p n:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ U u γ z V:ℝ}

/-- The two lists of coordinates may overlap. The frequencies and
    thresholds for different pairs of blocks are deterministic and may
    vary with both blocks. -/
structure Modes (n:ℕ) (B V:ℝ) (J I:Finset (Fin p)) where
  a:Fin J.card→ℂ
  b:Fin I.card→ℂ
  t:ℝ
  s:ℝ
  im:∀j,(a j).re=0
  ib:∀j,(b j).re=0
  fit:(B+1)*tangentRadius a t ≤ V*((1+J.card)*(1+I.card))*√(logSize n p)
  obs:tangentRadius b s ≤ V*((1+J.card)*(1+I.card))*√(logSize n p)

def jointError (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) {J I:Finset (Fin p)}
    (f:Modes n B V J I):ℝ:=
  ‖∫x,(tangentCF ν f.a f.t (coreIndex J) x-gaussian f.a f.t (pop (coreIndex J) P))*
    observedCF f.b f.s (coreIndex I) x ∂sample P n‖

/-- A dimension-uniform summation of signed mixed transform errors for
    the fitted and the observed blocks, under fourth moments. -/
theorem all_pairs (h:Parameters ν B η β M κ U u γ) (zn:0≤z) (vn:0≤V)
    (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (data:Data 1 M κ U u γ n P)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (s:ℝ) (central:curve A s∈Icc η (1-η))
    (f:∀J I:Finset (Fin p),Modes n B V J I):
    (∑J,∑I,weight A s z J * weight A s z I * jointError ν P (f J I)) ≤
      (powerPrice U η z)^2*jointCost 1 1 V M*(logSize n p^3/(n:ℝ)) := by
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn:0≤B:=by
    obtain ⟨x,hx⟩:=w.2.1.exists
    exact (abs_nonneg _).trans hx
  rw [←rate_sq]
  apply joint_sum (Move.design data) fac (h.lower.trans_le h.ordered) h.eta_pos
    zn central h.moment vn (fun J I=>jointError ν P (f J I)) (sq_nonneg _)
  intro J I
  exact mixed_fourier (Move.design data) h.moment wt bn (coreIndex J) (coreIndex I)
    (f J I).im (f J I).ib _ _ (f J I).fit (f J I).obs

end OrdinaryWildThreeHalves.EvenFit
end
end
