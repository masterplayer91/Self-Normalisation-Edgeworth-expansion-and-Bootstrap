import SelfNormalized.Section840CoreBase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildCountSupport.Specification (correl)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
abbrev rawBlockRow {p k:ℕ} (n:ℕ) (J:Fin k→Fin p) (x:Vec p):Vec k:=fun j=>x (J j)/sqrt n
def popQuadraticForm {k p:ℕ} (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p) (a:Fin k→ℂ):ℂ:=
  ∑j,∑l,a j*a l*(correl P (J j) (J l):ℂ)
namespace EvenFit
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

def Z (n:ℕ) (b:Fin m→ℂ) (I:Fin m→Fin p) (y:Vec p) :=
  linearWave b (rawBlockRow n I y)
def Dq (n:ℕ) (b:Fin m→ℂ) (s:ℝ) (I:Fin m→Fin p) (y:Vec p) :=
  quadraticWave b s (rawBlockRow n I y)
variable {α:Type*} [MeasurableSpace α]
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

def common (n:ℕ) (a:Fin k→ℂ) (s D:ℝ) (h:Vec p→ℝ) (x:Vec p) :=
  ((∑j,a j)/(n:ℂ))*((s:ℂ)/2+((√D:ℝ):ℂ)*(h x:ℂ))

def shift (n:ℕ) (a:Fin k→ℂ) (s D:ℝ) (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) :=
  Dq n a s J x - common n a s D h x

theorem center [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (a:Fin k→ℂ) (s D:ℝ) (J:Fin k→Fin p) :
    let f := fun x => 1+core (Z n a J x) (shift n a s D J h x)
    Integrable f (P:Measure (Vec p)) ∧
      (∫x, f x ∂(P:Measure (Vec p)))=1+popQuadraticForm P J a/(2*n) := by
  intro f
  let Y := fun x:Vec p=>outer (rawBlockRow n J x)
  have yi (j l:Fin k) : Integrable (fun x=>Y x j l) (P:Measure (Vec p)) := by
    simp only [Y,outer,rawBlockRow,div_mul_div_comm]
    exact ((cross_int data (J j) (J l)).1.div_const _)
  obtain ⟨qi,qe⟩:=quadratic_integral (P:Measure (Vec p)) a s Y yi
  have ci:Integrable (common n a s D h) (P:Measure (Vec p)) :=
    ((integrable_const _).add ((sc.int.ofReal (𝕜:=ℂ)).const_mul _)).const_mul _
  have e:f=fun x=>1+quad a s (Y x)+common n a s D h x := by
    funext x;unfold Y;rw [←core_row];unfold f shift core Dq Z;ring
  rw [e]
  refine ⟨((integrable_const _).add qi).add ci,?_⟩
  rw [integral_add (f:=fun x=>1+quad a s (Y x)) ((integrable_const (1:ℂ)).add qi) ci,
    integral_add (integrable_const (1:ℂ)) qi,qe]
  have ey:(fun j l=>∫x,Y x j l ∂(P:Measure (Vec p)))=fun j l=>pop J P j l/(n:ℝ):=by
    funext j l
    simp only [Y,outer,rawBlockRow,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg n),
      integral_div,pop]
  rw [ey]
  unfold common
  rw [integral_const_mul,
    integral_add (integrable_const ((s:ℂ)/2)) (g:=fun x:Vec p=>((√D:ℝ):ℂ)*(h x:ℂ)) ((sc.int.ofReal (𝕜:=ℂ)).const_mul _),
    integral_const_mul,integral_complex_ofReal,sc.zero,integral_const]
  simp only [quad,pop_diag data J,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one,
    popQuadraticForm,←mul_div_assoc,mul_one,←sum_div,←sum_mul]
  simp [pop,WildCountSupport.Specification.correl];ring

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

def mass (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) :=
  1+size (pick J x)+√|h x|

theorem mass_ge (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) : 1≤mass J h x := by
  unfold mass size
  linarith [sqrt_nonneg (energy (pick J x)),sqrt_nonneg |h x|]

theorem mass_bound (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) :
    mass J h x ^ 4 ≤ 64 * wallet J h x := by
  have four (a b:ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
    have q:(a+b)^2≤2*(a^2+b^2):=by nlinarith [sq_nonneg (a-b)]
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) q 2, sq_nonneg (a^2-b^2)]
  have t: (√|h x|)^4=h x^2:=by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (abs_nonneg _),sq_abs]
  have u:size (pick J x)^4≤quart J x:=size_four _
  unfold mass wallet
  nlinarith only [four (1+size (pick J x)) (√|h x|), four 1 (size (pick J x)),t,u,
    sq_nonneg (h x),show 0≤quart J x by unfold quart;positivity]

theorem mass_bound3 (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) :
    mass J h x ^ 3 ≤ 64 * wallet J h x :=
  (pow_le_pow_right₀ (mass_ge J h x) (by decide:3≤4)).trans (mass_bound J h x)

def guard (J:Fin k→Fin p) (h:Vec p→ℝ) (H T:ℝ) :=
  {x:Vec p| |h x|≤T ∧ ∀j, |x (J j)|≤H}

theorem guard_meas (J:Fin k→Fin p) (hm:Measurable h) (H T:ℝ) :
    MeasurableSet (guard J h H T) :=
by
    change MeasurableSet ({x| |h x| ≤ T} ∩ {x:Vec p| ∀j, |x (J j)|≤H})
    rw [Set.setOf_forall]
    exact (measurableSet_le hm.abs measurable_const).inter
      (MeasurableSet.iInter fun j=>measurableSet_le (measurable_pi_apply (J j)).abs measurable_const)

theorem guard_price (J:Fin k→Fin p) {H T B:ℝ} (hn:0≤H) (tn:0≤T) (bn:0≤B)
    (bh:1≤B*H^4) (bt:1≤B*T^2) (x:Vec p) (bad:x∉guard J h H T) :
    1 ≤ B*wallet J h x := by
  by_cases t:|h x|≤T
  · have e:¬∀j, |x (J j)|≤H:=fun h'=>bad ⟨t,h'⟩
    obtain ⟨j,jh⟩:=not_forall.mp e
    have u:=pow_le_pow_left₀ hn (le_of_not_ge jh) 4
    rw [pow_abs,abs_of_nonneg (show 0≤ x (J j)^4 by positivity)] at u
    have w: x (J j)^4 ≤ quart J x := by
      unfold quart
      refine (single_le_sum (s:=univ) (f:=fun j=>x (J j)^4) (fun _ _=>by positivity)
        (mem_univ j)).trans (le_mul_of_one_le_left (by positivity) ?_)
      exact_mod_cast (show 1≤k from Nat.one_le_of_lt j.isLt)
    refine bh.trans (mul_le_mul_of_nonneg_left (u.trans (w.trans ?_)) bn)
    unfold wallet
    linarith [sq_nonneg (h x),show 0≤quart J x by unfold quart;positivity]
  · exact bt.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ tn (le_of_not_ge t) 2).trans
      (wallet_bounds J h x).1) bn)

end OrdinaryWildThreeHalves.EvenFit.Signed
end
