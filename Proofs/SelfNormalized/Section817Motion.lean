import SelfNormalized.Section817Phase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {α:Type*} [MeasurableSpace α]

theorem comparison (n:ℕ) (P:ProbabilityMeasure α) (f g z u:α→ℂ)
    (fm:Measurable f) (fb:∀x,‖f x‖≤1) (gm:Measurable g) (gb:∀x,‖g x‖≤1)
    (zi:Integrable z (P:Measure α)) (zz:mean P z=0)
    (um:Measurable u) (iu:∀y,(u y).re=0) (ui:Integrable u (P:Measure α)) (uz:mean P u=0)
    {w:α→ℝ} {T A B D:ℝ} (c:Charge (P:Measure α) w T) (tn:0≤T)
    (an:0≤A) (bn:0≤B) (dn:0≤D)
    (ca:∀x,3*‖u x‖^2+2*‖u x‖*‖even (f x) (g x)-1‖ ≤ A*w x)
    (cb:∀x,2*‖u x‖*‖odd (f x) (g x)‖ ≤ B*w x)
    (cd:∀x,‖odd (f x) (g x)-z x‖ ≤ D*w x) :
    ‖(∫x,Complex.exp (∑i,u (x i))*observed f g x ∂sample P n)-
      ∫x,observed f g x ∂sample P n‖ ≤
      n*(A*T+B*T*(n*(B*T+D*T)))*attenuation P f g u^(n-2) := by
  obtain ⟨a,b,d⟩:=increment P f g z u fm fb gm gb zi zz um iu ui uz c an bn dn ca cb cd
  simp_rw [mod_observed]
  rw [averaged n P (mod_meas um fm) (fun y=>(mod_norm u f iu y).le.trans (fb y))
      (mod_meas um gm) (fun y=>(mod_norm u g iu y).le.trans (gb y)), averaged n P fm fb gm gb]
  exact power_discrepancy (attenuation_nn ..) (attenuation_le P fb gb iu) (mul_nonneg an tn)
    (mul_nonneg bn tn) (mul_nonneg dn tn) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..)) (le_max_of_le_left (le_max_left ..))
    (le_max_of_le_left (le_max_right ..)) a b d n

variable {p m n:ℕ} {P:ProbabilityMeasure (Vec p)} {M κ U:ℝ}

/-- Only a centered, square-integrable row score is required. The score
can use every coordinate, including coordinates outside the block I. -/
structure Score (P:ProbabilityMeasure α) (h:α→ℝ) (L:ℝ) : Prop where
  meas:Measurable h
  int:Integrable h (P:Measure α)
  zero:(∫y,h y ∂(P:Measure α))=0
  second:Charge (P:Measure α) (fun y=>h y^2) L

def wallet (I:Fin m→Fin p) (h:Vec p→ℝ) (y:Vec p) :=
  h y^2 + ((2:ℝ) + 2*quart I y)
def price (m:ℕ) (L M:ℝ) := L+(2+2*(m*(m*M)))

theorem wallet_charge {h:Vec p→ℝ} {L:ℝ} (sc:Score P h L)
    (data:dataClass P M κ U) (I:Fin m→Fin p) :
    Charge (P:Measure (Vec p)) (wallet I h) (price m L M) := by
  have hc:Charge (P:Measure (Vec p)) (fun _=>2) 2:=
    ⟨measurable_const,fun _=>by norm_num,integrable_const _,by simp⟩
  exact sc.second.add (hc.add ((quart_charge data I).mul (by norm_num:(0:ℝ)≤2)))

theorem wallet_bounds (I:Fin m→Fin p) (h:Vec p→ℝ) (y:Vec p) :
    let H:=|h y|
    let r:=size (pick I y)
    H^2≤wallet I h y ∧ H*r^2≤wallet I h y ∧ H*r≤wallet I h y ∧ r^3≤wallet I h y := by
  intro H r
  have a:0≤quart I y:=by unfold quart;positivity
  have b:r^4≤quart I y:=size_four _
  have l:r^2≤1+quart I y:=by nlinarith only [b,sq_nonneg (r^2-1/2)]
  have e:H^2=h y^2:=sq_abs _
  unfold wallet
  refine ⟨by linarith,?_,?_,?_⟩
  · nlinarith only [a,e,b,sq_nonneg (H-r^2),sq_nonneg H]
  · nlinarith only [a,e,l,sq_nonneg (H-r),sq_nonneg H]
  · nlinarith only [a,l,b,sq_nonneg (r-r^2),sq_nonneg (h y)]

def perturb (h:α→ℝ) (z:ℂ) (y:α) := z*(h y:ℂ)
theorem perturb_score {h:α→ℝ} {L:ℝ} {P:ProbabilityMeasure α} (sc:Score P h L)
    {z:ℂ} (iz:z.re=0) :
    Measurable (perturb h z) ∧ (∀y,(perturb h z y).re=0) ∧
    Integrable (perturb h z) (P:Measure α) ∧ mean P (perturb h z)=0 := by
  have hm:=sc.meas
  unfold perturb mean
  refine ⟨by fun_prop,fun y=>by simp [Complex.mul_re,iz],(sc.int.ofReal (𝕜:=ℂ)).const_mul _,?_⟩
  rw [integral_const_mul,integral_complex_ofReal,sc.zero];simp

def toll (u v T:ℝ) :=
  (3*u^2+2*u*C*v^2)*T+(2*u*C*v)*T*((2*u*C*v)*T+tangentTaylorConstant 0*v^3*T)

end OrdinaryWildThreeHalves.EvenFit.Motion
