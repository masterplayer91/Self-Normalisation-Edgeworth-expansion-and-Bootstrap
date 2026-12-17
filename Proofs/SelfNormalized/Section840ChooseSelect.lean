import SelfNormalized.Section840ChooseLimits
import SelfNormalized.Section840ChooseTiny
import SelfNormalized.Section840ChoosePoly
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
/-- For a single direction there is no sign-compatibility restriction on s. -/
structure OneBudget (n p k m:ℕ) (s H r L M κ U b ρ:ℝ) where
  K:ℝ
  E:ℝ
  c:ℝ
  W:ℝ
  B:ℝ
  a:ℝ
  Y:ℝ
  sz:|s|+step n p k L ρ≤Y
  sm:2*step n p k L ρ≤(1+|s|)/2
  md:movement k κ U s (step n p k L ρ)≤1
  q:Limits n p k s Y κ K H (ceiling n p r) B c L M ρ
  en:0≤E
  ku:(k:ℝ)≤K
  ru:rate n p≤1
  bc:n*B≤E*(rate n p)^2
  km:k≤m
  ap:0<a
  au:a≤1
  ak:a≤κ/2
  ac:a≤Motion.contraction b (slack ρ)
  fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n
  bulk:26*k*logSize n p≤a*n
  tiltCap:(jitterV n p k L ρ:ℝ)*contourSize k κ Y ≤ 2
  wn:0≤W
  sh:|s|≤W*√(logSize n p)

def OneBudget.value (g:OneBudget n p k m s H r L M κ U b ρ) :=
  blockConstant k g.K g.E g.c L M g.a κ U g.W ρ

/-- A common coefficient bounds both the transformed density error and
the displacement of the Gaussian reference mass. The smoothing tail is
charged separately to the summable loss. -/
theorem OneBudget.control (g : OneBudget n p k m s H r L M κ U b ρ) [NeZero n] [NeZero p]
    (kp0 : 0 < κ) (up : 0 < U) (ln : 0 ≤ L) (mn : 0 ≤ M) (rn : 0 ≤ ρ) (rho : ρ < 1) :
    0 ≤ g.value ∧
    priceOrtho n p k g.K g.E g.c L M g.a κ U g.Y ρ ≤ g.value * (rate n p)^2 ∧
    movement k κ U s (step n p k L ρ) ≤ g.value * (rate n p)^2 ∧
    noiseCost k (jitterV n p k L ρ) (step n p k L ρ) ≤ loss k (logSize n p) := by
  have kn := (Nat.cast_nonneg _).trans g.ku
  have ub := multiplier_bound kn g.en ln mn g.ap up g.c g.tiltCap
  have mb := motion_bound k kp0 U L ρ g.wn g.sh
  have pn : 0 ≤ priceOrtho n p k g.K g.E g.c L M g.a κ U g.Y ρ := by
    have cn := costK_nn n p k kn g.en g.c ln mn
    have ap := g.ap
    unfold priceOrtho integralK geom fitIntegral fitAbsorb fitRate
    positivity
  have mv : 0 ≤ movement k κ U s (step n p k L ρ) := by
    unfold movement step
    positivity
  have x : 0 ≤ multiplier k g.K g.E g.c L M g.a κ U :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact pn.trans ub) (sq_pos_of_pos (positive_rate n p))
  have y : 0 ≤ motionFee k κ U g.W L ρ :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact (mul_nonneg (by norm_num) mv).trans mb)
      (sq_pos_of_pos (positive_rate n p))
  unfold OneBudget.value blockConstant
  refine ⟨by positivity, ub.trans ?_, (le_trans ?_ mb).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [x,y]) (sq_nonneg _)
  · linarith only [mv]
  · exact mul_le_mul_of_nonneg_right (by linarith only [x]) (sq_nonneg _)
  · by_cases hk : k = 0
    · simp [hk,noiseCost,loss,exp_nonneg]
    haveI : NeZero k := ⟨hk⟩
    have ns := noise_step (k:=k) (n:=n) (p:=p) ln rn rho
    have h := exp_nonneg (-(((k:ℝ)+1)*logSize n p))
    unfold loss
    linarith only [ns,h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h]

#print axioms OneBudget.control

def OneFits (n p m:ℕ) (s H r L M κ U b ρ z:ℝ) : Prop :=
  ∀ J:Finset (Fin p), 1≤J.card → J.card≤truncOrder (rate n p) →
    ∃ g:OneBudget n p J.card m s H r L M κ U b ρ, g.value≤5*z^J.card

/-- Heights and exponential envelope are common to all thresholds in a window,
including zero and negative quantiles. -/
theorem select_one (mn:0≤M) (kp:0<κ) (hp:0<U) (ln:0≤L) (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (w1:1≤W) :
    ∃ c z δ:ℝ, 0<c ∧ c≤1/2 ∧ 0≤z ∧ 0<δ ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p], rate n p≤δ →
    ∀s:ℝ, |s|≤W*√(logSize n p) →
      OneFits n p ⌈5*(1+log n)⌉₊ s (height n p c) c L M κ U b ρ z := by
  have up : 0 < (1:ℝ) := zero_lt_one
  obtain ⟨A,wa,en⟩:=basic_cost w1 kp
  have a1:=w1.trans wa
  obtain ⟨c,E,cp,cu,uc,ac,e1,ec,er⟩:=small_height a1 w1 up
  let a:=min 1 (min (κ/2) (Motion.contraction b (slack ρ)))
  have cn:=contraction_pos bp (slack_range rn ru).1 (slack_range rn ru).2
  have ap:0<a:=by unfold a;positivity
  obtain ⟨δ,dp,mv⟩:=limits_last a1 e1 ln mn rn ru
  obtain ⟨ε,ep,ok⟩:=tiny_fields ap ln w1 up cp uc bp rn ru kp hp
  obtain ⟨z,zn,cc⟩:=blockConstant_geometric A E L M a κ U W ρ ap
  refine ⟨c,z,min c (min δ ε),cp,cu,zn,by positivity,?_⟩
  intro n p _ _ sr s sh J ne ku
  let k:=J.card
  have nc:1≤(k:ℝ):=by exact_mod_cast ne
  have an:=zero_le_one.trans a1
  have wn:=zero_le_one.trans w1
  have sc:=sr.trans (min_le_left ..)
  have rc:=sc.trans (cu.trans (by norm_num: (1:ℝ)/2≤1))
  have sr':=sr.trans (min_le_right ..)
  have t:=ok n p k ne ku (sr'.trans (min_le_right ..))
  obtain ⟨sm,md,fit,bulk,tc,_⟩:=t s sh
  have sz:|s|+step n p k L ρ≤(W+1)*√(logSize n p):=by
    have w:=(t 0 (by rw [abs_zero];positivity)).1
    rw [abs_zero] at w
    linarith only [w,sh,Real.one_le_sqrt.mpr (logSize_ge_one n p)]
  have km:k≤⌈5*(1+log n)⌉₊:=by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact (Nat.cast_le.mpr ku).trans ((order_dimension_bound n p rc).2.trans (Nat.le_ceil _))
  have en':=zero_le_one.trans e1
  have q:Limits n p k s ((W+1)*√(logSize n p)) κ ((k:ℝ)*A) (height n p c)
      (ceiling n p c) (scalebill n p E) ((k:ℝ)/32) L M ρ:=by
    obtain ⟨mg,tv⟩:=mv n p k ne ku (sr'.trans (min_le_left ..))
    obtain ⟨bh,bt⟩:=bills (n:=n) (p:=p) cp cp ec er
    have du:=zero_lt_one.trans_le (logSize_ge_one n p)
    refine ⟨by unfold height;positivity,by unfold ceiling;positivity,by unfold scalebill;positivity,
      bh,bt,one_le_mul_of_one_le_of_one_le nc a1,sh.trans (mul_le_mul_of_nonneg_right
      (wa.trans (le_mul_of_one_le_left an nc)) (sqrt_nonneg _)),en n p k,?_,mg,tv⟩
    rw [mul_assoc,mul_assoc]
    have h:=contribution cp w1 sh sc (by linarith)
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h an).trans ac)
      (Nat.cast_nonneg k)).trans_eq (by ring)
  have bc:(n:ℝ)*scalebill n p E≤E*rate n p^2:=by
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    unfold scalebill;rw [mul_div_cancel₀ _ np.ne']
  let g:OneBudget n p k ⌈5*(1+log n)⌉₊ s (height n p c) c L M κ U b ρ:=
    ⟨(k:ℝ)*A,E,k/32,W,scalebill n p E,a,(W+1)*√(logSize n p),
      sz,sm,md,q,en',le_mul_of_one_le_right (Nat.cast_nonneg _) a1,rc,bc,km,ap,min_le_left ..,
      (min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..),
      fit,bulk,tc,wn,sh⟩
  exact ⟨g,(cc k ne).trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

#print axioms select_one
end OrdinaryWildThreeHalves.EvenFit.Signed
