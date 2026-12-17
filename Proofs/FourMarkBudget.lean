import MeasurePrimitive
open MeasureTheory
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E Ω:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def truncFactor (K:ℝ):ℝ:=1+(1+K)*(2+K+K^2)+(1+K+K^2)^3
def quarticFactor (K:ℝ):ℝ:=truncFactor ((1+K)*K)*(1+K)^3

theorem primitive_cost_four_marks (u s k l:E){a K:ℝ}(ha:0≤a)(cap:a≤K)
    (u0:‖u‖≤a)(s0:‖s‖≤a^2)(k0:‖k‖≤a^3)(l0:‖l‖≤a^4):
    primitiveCost u s (k+l)≤quarticFactor K*a^3 :=by
  have K0:=ha.trans cap
  let D:=1+K
  have D1:1≤D:=by dsimp [D];linarith
  have D0:0≤D:=zero_le_one.trans D1
  have aD:a≤D*a:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right D1 ha
  have kD:‖k+l‖≤(D*a)^3:=by
    have q4:=mul_le_mul_of_nonneg_left cap (pow_nonneg ha 3)
    have D13: D≤D^3:=by simpa using pow_le_pow_right₀ D1 (by decide:1≤3)
    have q3:=mul_le_mul_of_nonneg_right D13 (pow_nonneg ha 3)
    rw [mul_pow];dsimp [D] at q3 ⊢
    nlinarith only [norm_add_le k l,k0,l0,q4,q3]
  have G:=primitive_cost_truncated u s (k+l) (a:=D*a) (K:=D*K) (mul_nonneg D0 ha)
    (mul_le_mul_of_nonneg_left cap D0) (u0.trans aD) (s0.trans (pow_le_pow_left₀ ha aD 2)) kD
  simpa only [quarticFactor,truncFactor,D,mul_pow,mul_assoc] using G

theorem MeasMarks.J {m:Marks Ω E}(h:MeasMarks m)(b):Measurable (m.J b):=by
  unfold Marks.J primitiveCost
  exact (((h.k b).norm.add ((((h.s b).add (h.k b)).norm).mul ((h.r b).norm.add (h.u b).norm))).add ((h.r b).norm.pow_const (3:ℕ)))

/-- The third-moment integral bound for the coupled original and Gaussian rows,
including the quartic polynomial mark required for the prepivoted cube.
The reference numerator is allowed to be unbounded. -/
theorem integrated_four_marks (μ:Measure Ω)[IsProbabilityMeasure μ](m:Marks Ω E)(me:MeasMarks m)
    (Y Z:Ω→ℝ)(Y0:∀x,0≤Y x)(Z0:∀x,0≤Z x)
    (y3:Integrable (fun x=>(1+Y x)^3) μ)(z3:Integrable (fun x=>(1+Z x)^3) μ)
    {h K:ℝ}(h0:0≤h)(h1:h≤1)(cap:∀x,h*(1+Y x)≤K)
    (c q:Ω→E)(split:∀x,m.k true x=c x+q x)
    (u:∀x,‖m.u true x‖≤h*(1+Y x))(s:∀x,‖m.s true x‖≤(h*(1+Y x))^2)
    (cc:∀x,‖c x‖≤(h*(1+Y x))^3)(cq:∀x,‖q x‖≤(h*(1+Y x))^4)
    (uG:∀x,‖m.u false x‖≤h*Z x)(sG:∀x,‖m.s false x‖≤h^2)(kG:∀x,m.k false x=0):
    (∀b,Integrable (m.J b) μ) ∧
    (∫x,m.Jsum x ∂μ) ≤ h^3*(quarticFactor K*(∫x,(1+Y x)^3 ∂μ)+4*(∫x,(1+Z x)^3 ∂μ)):=by
  have yt(x):m.J true x≤(quarticFactor K*h^3)*(1+Y x)^3:=by
    change primitiveCost _ _ (m.k true x)≤_
    rw [split]
    have H:=primitive_cost_four_marks _ _ _ _ (mul_nonneg h0 (by linarith [Y0 x])) (cap x) (u x) (s x) (cc x) (cq x)
    simpa only [mul_pow,mul_assoc] using H
  have zt(x):m.J false x≤(4*h^3)*(1+Z x)^3:=by
    change primitiveCost _ _ (m.k false x)≤_;rw [kG];exact primitive_cost_reference _ _ h0 h1 (Z0 x) (uG x) (sG x)
  have ia:=y3.const_mul (quarticFactor K*h^3)
  have ib:=z3.const_mul (4*h^3)
  have jt:Integrable (m.J true) μ:=ia.mono' (me.J true).aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (m.Jp true x)] using yt x))
  have jf:Integrable (m.J false) μ:=ib.mono' (me.J false).aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (m.Jp false x)] using zt x))
  refine ⟨fun b=>by cases b <;>assumption,?_⟩
  unfold Marks.Jsum;rw [integral_add jt jf]
  have it:=integral_mono jt ia yt
  have iz:=integral_mono jf ib zt
  rw [integral_const_mul] at it iz;nlinarith only [it,iz]
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.integrated_four_marks
