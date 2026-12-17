import SelfNormalized.Section840CoreCenter
import SelfNormalized.Section840SignedPhase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildCountSupport.Specification (correl)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

namespace EvenFit
open TwoSided
open One.Refit (contour)
open WildOrthantGeometry (bil)
variable {α : Type*} [MeasurableSpace α]
theorem sqint (data:dataClass P M κ U) (j:Fin p) :
    Integrable (fun y:Vec p=>(y j)^2) (P:Measure (Vec p)):=by
  apply ((data.1 j).2.2.1.add (integrable_const (1:ℝ))).mono'
    (((measurable_pi_apply j).pow_const 2).aestronglyMeasurable)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change y j^2≤y j^4+1
  nlinarith only [sq_nonneg (y j^2-1/2)]

theorem norm_price {μ:Measure α} {w:α→ℝ} {T:ℝ} (h:Charge μ w T) (g:α→ℂ) {c:ℝ}
    (cn:0≤c) (bd:∀x,‖g x‖≤c*w x) :
    ‖∫x,g x ∂μ‖ ≤ c*T :=
  (norm_integral_le_of_norm_le (h.int.const_mul c) (ae_of_all _ bd)).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.est cn)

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
theorem pop_phase (θ y:Vec k) (t:ℝ) (R:Table k):
    (quad (contour θ y) t R).re =
    (quad (contour θ 0) t R).re - bil R y y/2 := by
  have a:(∑j,∑l,(contour θ y j*contour θ y l*(R j l:ℂ)).re) =
      (∑j,∑l,(contour θ 0 j*contour θ 0 l*(R j l:ℂ)).re) - bil R y y:=by
    unfold bil
    rw [←sum_sub_distrib];apply sum_congr rfl; intro j _
    rw [←sum_sub_distrib];apply sum_congr rfl; intro l _
    simp [contour,Complex.mul_re,Complex.mul_im];ring
  have b(v:Vec k)(j:Fin k):
      (contour θ v j*(t:ℂ)/2*(R j j:ℂ)).re=θ j*t/2*R j j:=by
    simp [contour,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re]
  simp only [quad,Complex.sub_re,Complex.div_ofNat_re,Complex.re_sum,b,a]
  ring

theorem pop_corr_le_one (P:ProbabilityMeasure (Vec p)) {M κ K : ℝ} (data : dataClass P M κ K) (j l : Fin p) :
    |∫ y, y j * y l ∂(P : Measure (Vec p))| ≤ 1 := by
  have hj := sqint data j
  have hl := sqint data l
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ y, |y j * y l| ∂(P : Measure (Vec p)) ≤
      ∫ y, ((y j) ^ 2 + (y l) ^ 2) / 2 ∂(P : Measure (Vec p)) :=
    integral_mono (cross_int data j l).1.abs ((hj.add hl).div_const 2) fun y => by
      rw [abs_mul]
      nlinarith [sq_nonneg (|y j| - |y l|), sq_abs (y j), sq_abs (y l)]
  rw [integral_div, integral_add hj hl, (data.1 j).2.1, (data.1 l).2.1] at this
  linarith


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
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

structure Scale (a:Fin k→ℂ) (s D V:ℝ) : Prop where
  wave:(∑j, ‖a j‖)≤V
  level:|s|≤V
  score:√D≤V

variable {s V:ℝ} {a:Fin k→ℂ}

theorem Scale.nonneg (w:Scale a s D V) : 0≤V := (sqrt_nonneg _).trans w.score

theorem scaled_common (w:Scale a s D V) (n:ℕ) (h:Vec p→ℝ) (x:Vec p) :
    √‖common n a s D h x‖ ≤ V/√n*(1+√|h x|) := by
  have vn:=w.nonneg
  have va:‖∑j,a j‖≤V:=(norm_sum_le ..).trans w.wave
  have vs:‖(s:ℂ)/2 + (√D:ℝ)*(h x:ℂ)‖ ≤ V*(1+√|h x|)^2 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    norm_num
    have f:=mul_le_mul_of_nonneg_right w.score (abs_nonneg (h x))
    nlinarith only [f,w.level, vn, mul_nonneg vn (sqrt_nonneg |h x|),
      congrArg (V*·) (sq_sqrt (abs_nonneg (h x)))]
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (norm_nonneg _),common,norm_mul,norm_div,Complex.norm_natCast]
  refine (mul_le_mul (div_le_div_of_nonneg_right va (Nat.cast_nonneg _))
    vs (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,div_pow,sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem scaled_radius (w:Scale a s D V) (n:ℕ) (J:Fin k→Fin p)
    (h:Vec p→ℝ) (x:Vec p) :
    radius (Z n a J x) (shift n a s D J h x) ≤ 2*V/√n*mass J h x := by
  have vn:=w.nonneg
  have e:tangentRadius a s≤2*V:=by
    have r : √(|s|/2*(∑j,‖a j‖))≤V:=by
      apply (sq_le_sq₀ (sqrt_nonneg _) vn).mp
      rw [sq_sqrt (by positivity),sq]
      exact mul_le_mul (by linarith [w.level]) w.wave (by positivity) vn
    unfold tangentRadius;linarith [w.wave]
  have t:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e (sqrt_nonneg n))
    (show 0≤size (pick J x) from sqrt_nonneg _)
  have f:√‖shift n a s D J h x‖≤ √‖Dq n a s J x‖ + √‖common n a s D h x‖ := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (norm_nonneg _),add_sq,sq_sqrt (norm_nonneg _),sq_sqrt (norm_nonneg _)]
    have t1 : 0 ≤ 2 * √‖Dq n a s J x‖ * √‖common n a s D h x‖ := by positivity
    unfold shift
    exact (norm_sub_le ..).trans (by linarith)
  have g:=(raw_rad n a s J x).trans t
  unfold radius at *
  unfold mass
  have c:=scaled_common w n h x
  have t0:0≤V/√n*(1+√|h x|) := by positivity
  simp only [div_eq_mul_inv] at c g t0 ⊢
  linarith only [g,f,c,t0]

end OrdinaryWildThreeHalves.EvenFit.Signed
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {a:Fin k→ℂ} {s V H T c B:ℝ}

def factor (P:ProbabilityMeasure (Vec p)) (n:ℕ) (a:Fin k→ℂ) (s D:ℝ) (J:Fin k→Fin p)
    (h:Vec p→ℝ) (H T:ℝ) (z:Vec p→ℂ) :=
  mean P (fw (guard J h H T) z (shift n a s D J h))

/-- Both estimates use the original law, even for a subprobability transform.
The error for a killed row is accounted for by B, once at either sign. -/
theorem row [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (w:Scale a s D V) (J:Fin k→Fin p) (hn:0≤H) (tn:0≤T) (bn:0≤B)
    (bh:1≤B*H^4) (bt:1≤B*T^2)
    (hc:cap (guard J h H T) (Z n a J) (shift n a s D J h) c)
    (hr:cap (guard J h H T) (-Z n a J) (shift n a s D J h) c) :
    let F:=factor P n a s D J h H T
    let z:=Z n a J
    ‖even (F z) (F (-z)) - (1+popQuadraticForm P J a/(2*n))‖ ≤
       fee c (2*V/√n) B 4 * Motion.price k L M ∧
    ‖odd (F z) (F (-z))‖ ≤ fee c (2*V/√n) B 3 * Motion.price k L M := by
  intro F z
  let d:=shift n a s D J h
  let E:=guard J h H T
  let f:=fw E z d
  let g:=fw E (-z) d
  have em:=guard_meas J sc.meas H T
  have zm:Measurable z:=by unfold z Z linearWave rawBlockRow;fun_prop
  have dm:Measurable d:=by
    have hm:=sc.meas
    unfold d shift common Dq quadraticWave rawBlockRow;fun_prop
  have fi:Integrable f (P:Measure (Vec p)):=fw_int hc em zm dm
  have gi:Integrable g (P:Measure (Vec p)):=fw_int hr em zm.neg dm
  have cr:=wallet_charge sc data J
  have vn:=w.nonneg
  have vn':0≤2*V/√n:=by positivity
  have t(x:Vec p)(i:ℕ)(q:mass J h x^i≤64*wallet J h x) :
      radius (z x) (d x)^i≤64*(2*V/√n)^i*wallet J h x := by
    refine (pow_le_pow_left₀ (rnon _ _) (scaled_radius w n J h x) i).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left q (pow_nonneg vn' i)).trans_eq (by ring)
  have pnt:=bound hc hr bn cr.nn (guard_price J hn tn bn bh bt)
    (fun x=>t x 4 (mass_bound J h x)) (fun x=>t x 3 (mass_bound3 J h x))
  let q:=fun x=>1+core (z x) (d x)
  have r:=norm_price cr (fun x=>even (f x) (g x)-q x) (fee_nn c vn' bn 4) (fun x=>(pnt x).1)
  have t':=norm_price cr (fun x=>odd (f x) (g x)-z x) (fee_nn c vn' bn 3) (fun x=>(pnt x).2)
  obtain ⟨zi,ze⟩:=Z_mean data n a J
  obtain ⟨qi,qe⟩:=center (n:=n) data sc a s D J
  have i1:Integrable (fun x=>(f x+g x)/2) (P:Measure (Vec p)):=(fi.add gi).div_const _
  have i2:Integrable (fun x=>(f x-g x)/2) (P:Measure (Vec p)):=(fi.sub gi).div_const _
  unfold even at r
  unfold odd at t'
  erw [integral_sub i1 qi,integral_div,integral_add fi gi,qe] at r
  erw [integral_sub i2 zi,integral_div,integral_sub fi gi,ze,sub_zero] at t'
  exact ⟨r,t'⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
end
