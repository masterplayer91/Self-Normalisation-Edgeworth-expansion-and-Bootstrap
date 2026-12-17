import SelfNormalized.Section840SignedSymbol
import SelfNormalized.Section840SignedPower
import SelfNormalized.Section840CoreDelta
import SelfNormalized.Section840CoreSpectrum
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open One.Refit (contour)
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


open Section811
variable [NeZero n] [NeZero p]

def tiltedError (P:ProbabilityMeasure (Vec p)) (n:ℕ) (θ t:Vec k) (J:Fin k↪Fin p)
    (s:ℝ) (h:Vec p→ℝ) (H T:ℝ) :=
  (valAt P n θ t J s h H T 1)^n -
    Complex.exp (quad (contour θ t) 0 (pop J P))*(1+n*symbol n P (contour θ t) J s h)

omit [NeZero p] in
theorem one_transform (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (t:Vec k) (kn:0≤κ)
    (an:0≤a) (au:a≤1) (ak:a≤κ/2)
    (w:Scale (contour θ t) s (logSize n p) W)
    (bd:∀ε:ℝ,ε^2=1 → ‖valAt P n θ t J s h H T ε‖ ≤ screen P n θ t J a) :
    ‖tiltedError P n θ t J s h H T‖ ≤ exp (peak P θ J)*exp (-(a*min (n:ℝ) (energy t))) *
      (8*bill n W B c (Motion.price k L M)) := by
  obtain ⟨_,e,o⟩:=one_row data sc st t w
  have q:=tilted_power (n:=n) (screen_lower data kn J n θ t au)
    (bd 1 (by norm_num)) (screen_base data J n θ t an ak) (base_bound data J n w.wave) e o
  rw [screen_pow,base_pow] at q
  exact q

theorem one_curve (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (w:Scale (contour θ 0) s (logSize n p) (K*√(logSize n p)))
    (kn:0≤κ) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2) (t:Vec k)
    (an:0≤a) (au:a≤1) (ak:a≤κ/2)
    (bd:∀ε:ℝ, ε^2=1 → ‖valAt P n θ t J s h H T ε‖ ≤ screen P n θ t J a) :
    ‖tiltedError P n θ t J s h H T‖ ≤ exp (bil (pop J P) θ θ / 2) *
      (8*costK n p k K E c L M*((1+energy t)^6*exp (-(a*min (n:ℝ) (energy t))))) := by
  have ks:0≤K:=le_trans (Nat.cast_nonneg _) ku
  have du:1≤√(logSize n p):=one_le_sqrt.mpr (logSize_ge_one n p)
  have et:=e_non t
  have rn:0≤Motion.price k L M:=by unfold Motion.price;positivity
  have t1:=scale_freq (ku.trans (le_mul_of_one_le_right ks du)) w t
  rw [show 2*(K*√(logSize n p))*(1+energy t) =
    2*K*(1+energy t)*√(logSize n p) by ring] at t1
  have u:=bill_bound (show 0≤2*K*(1+energy t) by positivity) en rn st.bn c ru bc
  have v:=(grow (show 0≤2*K by positivity) en rn c
    (le_add_of_nonneg_right et : 1≤1+energy t))
  have g:=u.trans (mul_le_mul_of_nonneg_right v (sq_nonneg _))
  refine (one_transform data sc st t kn an au ak t1 bd).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤8)) (by positivity)).trans_eq ?_)
  rw [peak,Real.exp_add,costK]
  ring


theorem one_residual
    (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (room:Room n p k θ s (K*√(logSize n p)) B c L M ρ)
    (kn:0≤κ) (ln:0≤L) (mn:0≤M) (en:0≤E) (ku:(k:ℝ)≤K)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2)
    (cr:projectedGap P m b ρ) (kp:0<k) (km:k≤m) (bp:0<b) (rn:0≤ρ) (rho:ρ<1)
    (ap:0<a) (au:a≤1) (ak:a≤κ/2) (ac:a≤Motion.contraction b (slack ρ))
    (win:Motion.window k n p L b (slack ρ) S) (sn:0≤S) (vp:0<v)
    (ξ:EuclideanSpace ℝ (Fin k)) :
    ‖tiltedError P n θ (fitFreq ξ) J s h H T‖ ≤ exp (bil (pop J P) θ θ/2) *
      (8*delta n p k K E c L M a v S ξ) := by
  let F:=exp (-(2*π^2*v*‖ξ‖^2))
  let z:=8*costK n p k K E c L M
  have zn:0≤z:=mul_nonneg (by norm_num) (costK_nn _ _ _ ((Nat.cast_nonneg _).trans ku) en _ ln mn)
  have fn:0≤F:=exp_nonneg _
  let t:=fitFreq ξ
  rw [delta,←mul_div_assoc 8,←mul_div_assoc,←mul_assoc 8 (costK ..),le_div_iff₀ (exp_pos _)]
  by_cases ok:√(energy t)≤S
  · have ban:=band_of_window t bp ln win ok
    have est:=one_curve data sc st room.real kn ln mn en ku ru bc t ap.le au ak
      (fun _ he=>screened data sc st room cr kp km bp rn rho t ban ac he)
    refine (mul_le_mul_of_nonneg_right est fn).trans ?_
    rw [mul_assoc,mul_assoc _ _ F]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zn) (exp_nonneg _)
    unfold Motion.major
    apply le_add_of_le_of_nonneg _ (by unfold fitGauss fitAbsorb;positivity)
    simp only [t,F,fitDelta,fit_energy,sq_sqrt (Nat.cast_nonneg n),le_refl]
  · have est:=one_curve data sc st room.real kn ln mn en ku ru bc t
      le_rfl zero_le_one (by positivity : (0:ℝ)≤κ/2) (by
        intro ε he
        rw [screen,zero_mul,sub_zero]
        exact magnitude data sc st he room.real room.mgf t)
    rw [zero_mul,neg_zero,exp_zero,mul_one] at est
    refine (mul_le_mul_of_nonneg_right est fn).trans ?_
    rw [mul_assoc,mul_assoc _ _ F]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zn) (exp_nonneg _)
    unfold Motion.major
    exact le_add_of_nonneg_of_le (by unfold fitDelta;positivity)
      (high_tail vp ξ (lt_of_not_ge ok) sn)

#print axioms one_residual
end OrdinaryWildThreeHalves.EvenFit.Signed
