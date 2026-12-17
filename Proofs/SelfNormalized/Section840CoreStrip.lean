import SelfNormalized.Section840CoreRow
import SelfNormalized.Section840CoreWindow
import SelfNormalized.Section840SignedTrial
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

def incline (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ) (h:Vec p→ℝ) (t:Vec k) (x:Vec p) :=
  projection J (linear n ε t) (quadPart n s t) x +
    (∑j,t j)/(n:ℝ)*(s/2+√D*h x)
theorem incline_meas (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (hm:Measurable h) (t:Vec k) : Measurable (incline n ε J s D h t) := by
  unfold incline projection;fun_prop

theorem phase_eq (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (h:Vec p→ℝ) (θ t:Vec k) (x:Vec p) :
    signedZ n ε (contour θ t) J x - shift n (contour θ t) s D J h x =
       ↑(incline n ε J s D h θ x) + imag (incline n ε J s D h t x) := by
  have sqn:(√(n:ℝ):ℂ)^2=(n:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [signedZ,shift,common,contour,Z,Dq,linearWave,quadraticWave,
    incline,imag,projection,linear,quadPart,rawBlockRow,
    Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  simp only [mul_sum,sum_mul,sum_div,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [div_pow,sqn]
  ring

theorem phase_real (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (h:Vec p→ℝ) (θ t:Vec k) (x:Vec p) :
    (signedZ n ε (contour θ t) J x - shift n (contour θ t) s D J h x).re =
       incline n ε J s D h θ x := by rw [phase_eq,Complex.add_re,Complex.ofReal_re,imag_re,add_zero]

def tilt (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ) (h:Vec p→ℝ) (θ:Vec k) (H T:ℝ) :=
  (guard J h H T).indicator (fun x=>exp (incline n ε J s D h θ x))

theorem tilt_meas (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (hm:Measurable h) (θ:Vec k) (H T:ℝ) : Measurable (tilt n ε J s D h θ H T) :=
  (incline_meas n ε J s D hm θ).exp.indicator (guard_meas J hm H T)

theorem tilt_nn (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (h:Vec p→ℝ) (θ:Vec k) (H T:ℝ) (x:Vec p) : 0 ≤ tilt n ε J s D h θ H T x :=
  Set.indicator_nonneg (fun _ _=>exp_nonneg _) _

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

def base (P:ProbabilityMeasure (Vec p)) (n:ℕ) (a:Fin k→ℂ) (J:Fin k→Fin p) :=
  popQuadraticForm P J a/(2*n)

theorem base_as (P:ProbabilityMeasure (Vec p)) (n:ℕ) (a:Fin k→ℂ) (J:Fin k→Fin p) :
    base P n a J=quad a 0 (pop J P)/n := by
  simp only [quad,Complex.ofReal_zero,mul_zero,zero_div,zero_mul,sum_const_zero,sub_zero]
  change popQuadraticForm P J a/(2*n) = popQuadraticForm P J a/2/n
  ring

theorem base_bound {a:Fin k→ℂ} {V:ℝ} (data:dataClass P M κ U)
    (J:Fin k→Fin p) (n:ℕ) (wv:(∑j,‖a j‖)≤V) :
    ‖base P n a J‖ ≤ V^2/n := by
  rw [base_as,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have t:=quad_limit a 0 (pop J P) zero_le_one
    (fun j l=>pop_corr_le_one P data (J j) (J l))
  simp only [tangentRadius,abs_zero,zero_div,zero_mul,sqrt_zero,add_zero,mul_one] at t
  exact t.trans (pow_le_pow_left₀ (by positivity) wv _)

theorem base_real (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ t:Vec k) (J:Fin k→Fin p) :
    (base P n (contour θ t) J).re =
       (bil (pop J P) θ θ /2 - bil (pop J P) t t /2)/n := by
  rw [base_as,←Complex.ofReal_natCast,Complex.div_ofReal_re,pop_phase]
  have e:(quad (contour θ 0) 0 (pop J P)).re=bil (pop J P) θ θ/2:=by
    simp [quad,contour,Complex.div_ofNat_re,Complex.re_sum,bil]
    congr 1
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro l _;ring
  rw [e]

theorem base_zero (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ:Vec k) (J:Fin k→Fin p) :
    base P n (contour θ 0) J=↑(bil (pop J P) θ θ/2/n:ℝ) := by
  apply Complex.ext
  · simp [base_real,bil]
  · rw [base_as,←Complex.ofReal_natCast]
    simp [quad,contour,Complex.div_ofNat_im,Complex.im_sum]

theorem exp_base {q:ℂ} {r V:ℝ} (hr:1≤r) (hq:‖Complex.exp q‖≤r) (qv:‖q‖≤V) :
    ‖(1+q)-Complex.exp q‖ ≤ r*(16*V^2) := by
  have a:=shifted 0 q 0 (m:=r) (by simpa using hr) (by simpa using hq)
  simp only [zero_add,sub_zero,Complex.exp_zero,one_mul,norm_zero,add_zero] at a
  rw [norm_sub_rev]
  exact a.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) qv 2) (by norm_num))
    (zero_le_one.trans hr))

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

structure Strip (n:ℕ) (J:Fin k↪Fin p) (h:Vec p→ℝ) (θ:Vec k) (s H T B c:ℝ) : Prop where
  hn : 0≤H
  tn : 0≤T
  bn : 0≤B
  bh : 1≤B*H^4
  bt : 1≤B*T^2
  upper : ∀ε:ℝ, ε^2=1 → ∀x∈guard J h H T, incline n ε J s (logSize n p) h θ x≤c

variable {J:Fin k ↪ Fin p} {s H T B c V:ℝ} {θ:Vec k}

def valAt (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ t:Vec k) (J:Fin k↪Fin p)
    (s:ℝ) (h:Vec p→ℝ) (H T ε:ℝ) :=
  factor P n (contour θ t) s (logSize n p) J h H T (signedZ n ε (contour θ t) J)

structure Room (n p k:ℕ) (θ:Vec k) (s V B c L M ρ:ℝ) : Prop where
  real : Scale (contour θ 0) s (logSize n p) V
  mgf : tax n V B c (Motion.price k L M)≤1/n
  tv : variation c (2*V/√n) B * Motion.price k L M ≤ (1-ρ)/8

theorem val_bounds [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (t:Vec k)
    (w:Scale (contour θ t) s (logSize n p) V) :
    let f:=valAt P n θ t J s h H T
    let R:=Motion.price k L M
    ‖even (f 1) (f (-1)) - (1+base P n (contour θ t) J)‖ ≤ rawFee n V B c R 4 ∧
    ‖odd (f 1) (f (-1))‖ ≤ rawFee n V B c R 3 := by
  let a:=contour θ t
  let z:=Z n a J
  let d:=shift n a s (logSize n p) J h
  have plus:signedZ n 1 a J=z:=by funext x;simp [signedZ,z]
  have minus:signedZ n (-1) a J= -z:=by funext x;simp [signedZ,z]
  have caps (ε:ℝ) (e:ε^2=1) : cap (guard J h H T) (signedZ n ε a J) d c := by
    intro x good
    rw [show (signedZ n ε a J x-d x).re = _ from phase_real n ε J s _ h θ t x]
    exact st.upper ε e x good
  have pl:=caps 1 (by norm_num)
  have mi:=caps (-1) (by norm_num)
  rw [plus] at pl
  rw [minus] at mi
  dsimp only [valAt]
  rw [plus,minus]
  exact row data sc w J st.hn st.tn st.bn st.bh st.bt pl mi

theorem val_real (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ:Vec k) (J:Fin k↪Fin p)
    (s:ℝ) (h:Vec p→ℝ) (H T ε:ℝ) :
    valAt P n θ 0 J s h H T ε =
      ↑(∫x,tilt n ε J s (logSize n p) h θ H T x ∂(P:Measure (Vec p)) : ℝ) := by
  unfold valAt factor mean
  rw [←integral_complex_ofReal]
  apply integral_congr_ae;filter_upwards with x
  unfold fw tilt
  by_cases good:x∈guard J h H T
  · rw [Set.indicator_of_mem good,Set.indicator_of_mem good,phase_eq,Complex.ofReal_exp]
    simp [incline,projection,linear,quadPart,imag]
  · rw [Set.indicator_of_not_mem good,Set.indicator_of_not_mem good];simp

end OrdinaryWildThreeHalves.EvenFit.Signed
end
