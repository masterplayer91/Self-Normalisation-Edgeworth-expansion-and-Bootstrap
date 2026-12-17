import SelfNormalized.Section840ChooseBase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
set_option maxHeartbeats 3500000
theorem tangent_wave_remainder (z d:ℂ) (b:ℝ) (cap:(z-d).re≤b):
    ‖Complex.exp (z-d)-(1+z+z^2/2-d)‖≤tangentTaylorConstant b*(‖z‖+sqrt ‖d‖)^3:=by
  let r:=‖z‖+sqrt ‖d‖
  have rn:0≤r:=add_nonneg (norm_nonneg _) (sqrt_nonneg _)
  have zr:‖z‖≤r:=le_add_of_nonneg_right (sqrt_nonneg _)
  have sr:sqrt ‖d‖≤r:=le_add_of_nonneg_left (norm_nonneg _)
  have ds: (sqrt ‖d‖)^2=‖d‖:=sq_sqrt (norm_nonneg _)
  have dr:‖d‖≤r^2:=ds.symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) sr 2)
  by_cases ru:r≤1
  · have dsmall:‖d‖≤sqrt ‖d‖:=by
      have h:=(mul_le_mul_of_nonneg_left (sr.trans ru) (sqrt_nonneg ‖d‖))
      nlinarith only [ds,h]
    have zm:‖z-d‖≤r:=(norm_sub_le z d).trans (add_le_add_left dsmall _)
    have r3:0≤r^3:=pow_nonneg rn _
    have tr:=complex_quadratic_remainder (z-d)
    have pre: |(z-d).re|≤1:=(Complex.abs_re_le_norm _).trans (zm.trans ru)
    have tr':‖Complex.exp (z-d)-(1+(z-d)+(z-d)^2/2)‖≤(4+exp 1)*exp 1*r^3:=
      tr.trans (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr pre) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) zm _) (by positivity) (by positivity))
    have d2:‖d‖^2≤r^3:=by
      have a:=mul_le_mul dr (dsmall.trans sr) (norm_nonneg _) (sq_nonneg r)
      nlinarith only [a]
    have zd:‖z‖*‖d‖≤r^3:=by
      have a:=mul_le_mul zr dr (norm_nonneg _) rn;nlinarith only [a]
    have diff:(1+(z-d)+(z-d)^2/2)-(1+z+z^2/2-d)=d^2/2-z*d:=by ring
    have nd:‖d^2/2-z*d‖≤2*r^3:=by
      apply (norm_sub_le ..).trans
      rw [norm_div,norm_pow,norm_mul]
      norm_num only [Complex.norm_ofNat]
      have h1:‖d‖^2/(2:ℝ)≤r^3:=(div_le_self (sq_nonneg _) (by norm_num)).trans d2
      exact (add_le_add h1 zd).trans_eq (by ring)
    have h:=norm_sub_le_norm_sub_add_norm_sub (Complex.exp (z-d)) (1+(z-d)+(z-d)^2/2) (1+z+z^2/2-d)
    rw [diff] at h
    apply (h.trans (add_le_add tr' nd)).trans
    change _≤tangentTaylorConstant b*r^3
    dsimp only [tangentTaylorConstant]
    nlinarith only [r3,mul_nonneg (exp_nonneg b) r3]
  · have one:1≤r:=le_of_not_ge ru
    have pow1:1≤r^3:=one_le_pow₀ one
    have pow2:r^2≤r^3:=pow_le_pow_right₀ one (by decide)
    have powr:r≤r^3:=by simpa using pow_le_pow_right₀ one (by decide : 1≤3)
    have hp:‖1+z+z^2/2-d‖≤1+‖z‖+‖z‖^2/2+‖d‖:=by
      apply (norm_sub_le ..).trans
      apply add_le_add_right
      apply (norm_add_le ..).trans
      rw [norm_div,norm_pow];norm_num;simpa using norm_add_le (1:ℂ) z
    have hab:‖Complex.exp (z-d)‖≤exp b:=by rw [Complex.norm_exp];exact exp_le_exp.mpr cap
    have a:=pow_le_pow_left₀ (norm_nonneg z) zr 2
    apply ((norm_sub_le ..).trans (add_le_add hab hp)).trans
    change _≤tangentTaylorConstant b*r^3
    dsimp only [tangentTaylorConstant]
    have h1:‖z‖^2/(2:ℝ)≤r^3:=(div_le_self (sq_nonneg _) (by norm_num)).trans (a.trans pow2)
    have h2:1+‖z‖+‖z‖^2/(2:ℝ)+‖d‖≤4*r^3:=
      (add_le_add (add_le_add (add_le_add pow1 (zr.trans powr)) h1) (dr.trans pow2)).trans_eq (by ring)
    have h3:exp b≤exp b*r^3:=le_mul_of_one_le_right (exp_nonneg _) pow1
    calc _ ≤ exp b*r^3+4*r^3:=add_le_add h3 h2
         _ = (exp b+4)*r^3:=by ring
         _ ≤ _:=mul_le_mul_of_nonneg_right (by linarith only [show 0≤(4+exp 1)*exp 1 by positivity]) (pow_nonneg rn _)
namespace EvenFit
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
def even (u v:ℂ) := (u+v)/2
def odd (u v:ℂ) := (u-v)/2

theorem even_le {u v:ℂ} {m:ℝ} (hu:‖u‖≤m) (hv:‖v‖≤m) : ‖even u v‖ ≤ m := by
  unfold even; rw [norm_div];norm_num
  linarith [norm_add_le u v]

theorem odd_le {u v:ℂ} {m:ℝ} (hu:‖u‖≤m) (hv:‖v‖≤m) : ‖odd u v‖ ≤ m := by
  unfold odd; rw [norm_div];norm_num
  linarith [norm_sub_le u v]
def plus (z d:ℂ) := Complex.exp (z-d)
def minus (z d:ℂ) := Complex.exp (-z-d)
end EvenFit
end OrdinaryWildThreeHalves
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def cost (c:ℝ) := exp 1 + 4 + exp c + tangentTaylorConstant c
theorem cost_big (c:ℝ) : 4 ≤ cost c ∧ exp 1+3 ≤ cost c ∧
    exp c + 2 ≤ cost c ∧ tangentTaylorConstant c ≤ cost c := by
  have t:0 ≤ tangentTaylorConstant c := by unfold tangentTaylorConstant;positivity
  unfold cost
  have e:=exp_pos 1
  have a:=exp_pos c
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem cost_nn (c:ℝ) : 0 ≤ cost c := le_trans (by norm_num) (cost_big c).1

/-- Common tilt, opposite linear parts, identical quadratic and score shifts. -/
theorem paired {z d:ℂ} {c:ℝ} (cap:(z-d).re≤c) (cap':(-z-d).re≤c) :
    ‖even (plus z d) (minus z d) - (1+core z d)‖ ≤ cost c * radius z d ^ 4 ∧
    ‖odd (plus z d) (minus z d) - z‖ ≤ cost c * radius z d ^ 3 := by
  have rn:=rnon z d
  obtain ⟨-,h1,h2,h3⟩:=cost_big c
  constructor
  · by_cases sm:radius z d ≤ 1
    · exact (small_avg sm).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    have big:=le_of_not_ge sm
    have a:‖plus z d‖ ≤ exp c := by rw [plus,Complex.norm_exp];exact exp_le_exp.mpr cap
    have b:‖minus z d‖ ≤ exp c := by rw [minus,Complex.norm_exp];exact exp_le_exp.mpr cap'
    refine (norm_sub_le ..).trans ((add_le_add (even_le a b) (norm_add_le ..)).trans ?_)
    rw [norm_one]
    have h:0≤cost c:=cost_nn c
    linarith only [core_le z d, pow_le_pow_right₀ big (by decide:2≤4),
      one_le_pow₀ big (n:=4),mul_le_mul_of_nonneg_right h2 (pow_nonneg rn 4),
      le_mul_of_one_le_right (exp_nonneg c) (one_le_pow₀ big (n:=4))]
  · have a:=tangent_wave_remainder z d c cap
    have b:=tangent_wave_remainder (-z) d c cap'
    rw [norm_neg] at b
    rw [show odd (plus z d) (minus z d) - z =
      odd (Complex.exp (z-d)-(1+z+z^2/2-d))
        (Complex.exp (-z-d)-(1+(-z)+(-z)^2/2-d)) by unfold odd plus minus;ring]
    exact (odd_le a b).trans (mul_le_mul_of_nonneg_right h3 (by positivity))

/-- A kill has a constant price plus the local powers. The fourth
moment will be used only for the price of a deleted row. -/
theorem killed (z d:ℂ) (c:ℝ) :
    ‖even 0 0 - (1+core z d)‖ ≤ cost c * (radius z d ^ 4 + 1) ∧
    ‖odd 0 0 - z‖ ≤ cost c * (radius z d ^ 3 + 1) := by
  simp only [even,odd,zero_add,sub_zero,zero_div,zero_sub,norm_neg]
  have rn:=rnon z d
  have h:‖1+core z d‖≤1+radius z d^2:=by
    simpa only [norm_one] using (norm_add_le (1:ℂ) (core z d)).trans
      (add_le_add_left (core_le z d) _)
  have z1 : ‖z‖ ≤ radius z d := le_add_of_nonneg_right (sqrt_nonneg _)
  constructor
  · nlinarith only [h,sq_nonneg (radius z d^2 - 1),pow_nonneg rn 4,
      mul_le_mul_of_nonneg_right (cost_big c).1 (show 0≤radius z d^4+1 by positivity)]
  · have f:radius z d ≤ radius z d^3+1 := by
      rcases le_total (radius z d) 1 with a|a
      · linarith [pow_nonneg rn 3]
      · linarith [pow_le_pow_right₀ a (by decide:1≤3)]
    linarith only [z1,f,rn,mul_le_mul_of_nonneg_right (cost_big c).1
      (show 0≤radius z d^3+1 by positivity)]

end OrdinaryWildThreeHalves.EvenFit.Signed
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
variable {z d:α→ℂ} {E:Set α} {c V B T:ℝ}

def fw (E:Set α) (z d:α→ℂ) := E.indicator (fun x=>Complex.exp (z x-d x))

def cap (E:Set α) (z d:α→ℂ) (c:ℝ):Prop := ∀x∈E, (z x-d x).re≤c

theorem fw_le (hc:cap E z d c) (x:α) : ‖fw E z d x‖≤exp c := by
  unfold fw
  by_cases t:x∈E
  · rw [Set.indicator_of_mem t,Complex.norm_exp]; exact exp_le_exp.mpr (hc x t)
  · rw [Set.indicator_of_not_mem t,norm_zero];exact exp_nonneg _

theorem fw_int (hc:cap E z d c) (em:MeasurableSet E) (zm:Measurable z) (dm:Measurable d) :
    Integrable (fw E z d) μ :=
  (integrable_const (exp c)).mono' (((zm.sub dm).cexp).indicator em).aestronglyMeasurable
    (ae_of_all _ (fw_le hc))

def fee (c V B:ℝ) (i:ℕ) := cost c*(64*V^i+B)
theorem fee_nn (c:ℝ) (vn:0≤V) (bn:0≤B) (i:ℕ) : 0≤fee c V B i :=
  mul_nonneg (cost_nn c) (by positivity)

theorem bound (hc:cap E z d c) (hr:cap E (-z) d c)
    {w:α→ℝ} (bn:0≤B) (wn:∀x,0≤w x)
    (del:∀x∉E,1≤B*w x)
    (a:∀x,radius (z x) (d x)^4 ≤ 64*V^4*w x)
    (b:∀x,radius (z x) (d x)^3 ≤ 64*V^3*w x)
    (x:α) :
    let f:=fw E z d x
    let g:=fw E (-z) d x
    ‖even f g-(1+core (z x) (d x))‖ ≤ fee c V B 4 * w x ∧
    ‖odd f g-z x‖ ≤ fee c V B 3 * w x := by
  dsimp only [fw,fee,Pi.neg_apply]
  simp only [mul_assoc (cost c),add_mul]
  by_cases t:x∈E
  · simp only [Set.indicator_of_mem t,Pi.neg_apply]
    have r:=paired (hc x t) (hr x t)
    have q:=mul_nonneg bn (wn x)
    exact ⟨r.1.trans (mul_le_mul_of_nonneg_left ((a x).trans (le_add_of_nonneg_right q))
      (cost_nn _)),r.2.trans (mul_le_mul_of_nonneg_left ((b x).trans
        (le_add_of_nonneg_right q)) (cost_nn _))⟩
  · simp only [Set.indicator_of_not_mem t]
    have r:=killed (z x) (d x) c
    exact ⟨r.1.trans (mul_le_mul_of_nonneg_left (add_le_add (a x) (del x t)) (cost_nn _)),
       r.2.trans (mul_le_mul_of_nonneg_left (add_le_add (b x) (del x t)) (cost_nn _))⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
end
