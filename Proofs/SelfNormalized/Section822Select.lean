import SelfNormalized.Section822Global
import SelfNormalized.Section822Scale
import SelfNormalized.Section822Incline
import SelfNormalized.Section822Poly
import SelfNormalized.Section822Tiny
import SelfNormalized.Section822SmallLimits
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}
variable {F:Table p} {G T d:ℝ}
variable {v:ℝ}

/-- All scalar restrictions can be satisfied by constants chosen before
n, p, the law, the level or the subset. -/
theorem choose_budgets : Universal := by
  intro M κ U L b ρ u W mn kp hp ln bp rn ru up w1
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
  intro n p _ _ sr s us sh J ne ku
  let k:=J.card
  have nc:1≤(k:ℝ):=by exact_mod_cast ne
  have an:=zero_le_one.trans a1
  have wn:=zero_le_one.trans w1
  have sc:=sr.trans (min_le_left ..)
  have rc:=sc.trans (cu.trans (by norm_num: (1:ℝ)/2≤1))
  have sr':=sr.trans (min_le_right ..)
  have t:=ok n p k ne ku (sr'.trans (min_le_right ..))
  obtain ⟨sm,md,fit,bulk,tc,price⟩:=t s sh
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
  let g:Budget n p k ⌈5*(1+log n)⌉₊ s (height n p c) c L M κ U b ρ:=
    ⟨(k:ℝ)*A,E,k/32,W,scalebill n p E,a,(W+1)*√(logSize n p),u,
      sz,sm,md,q,en',le_mul_of_one_le_right (Nat.cast_nonneg _) a1,rc,bc,km,ap,min_le_left ..,
      (min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..),
      fit,bulk,tc,wn,sh,cp.le,up.le,us,price⟩
  exact ⟨g,(cc k ne).trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
