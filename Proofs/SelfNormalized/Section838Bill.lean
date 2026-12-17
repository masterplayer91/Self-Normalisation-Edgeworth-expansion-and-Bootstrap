import SelfNormalized.Section838Translate
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
def radCap (κ q:ℝ) (k:ℕ):=4*q*(1+1/κ)*(1+k)^2
theorem red {x y:ℝ} (xn:0≤x) (yn:0≤y):
    1≤(1+x)*(1+y)^2 ∧
    y^2*x≤(1+x)*(1+y)^2 ∧
    (1+x)*(1+y)≤(1+x)*(1+y)^2:=by
  have a:1≤1+x:=by linarith
  have b:1≤1+y:=by linarith
  have c:(1+y)≤(1+y)^2:=by nlinarith
  exact ⟨one_le_mul_of_one_le_of_one_le a (b.trans c),by rw [mul_comm];gcongr<;>linarith,
    mul_le_mul_of_nonneg_left c (by linarith)⟩
theorem radius_bounds {v:Vec p} {μ:ℝ}
    (kp:0<κ) (hq:1≤q)
    (en:OrdinaryWildThreeHalves.energy v≤(k:ℝ)^2*(1/κ))
    (step:q^2*(1/κ)/2-q*cap κ q k≤log μ):
    4≤radCap κ q k ∧ OrdinaryWildThreeHalves.energy v ≤ (radCap κ q k)^2 ∧
    q^2*OrdinaryWildThreeHalves.energy v/2-q*radCap κ q k≤log μ:=by
  have kn:=Nat.cast_nonneg (α:=ℝ) k
  have kk:0≤1/κ:=by positivity
  obtain ⟨a,b,c⟩:=red kk kn
  let x:=(1+1/κ)*(1+(k:ℝ))^2
  change 1≤x at a
  have nn:0≤x:=zero_le_one.trans a
  have bn:4≤radCap κ q k:=by
    unfold radCap;unfold x at a
    linarith only [one_le_mul_of_one_le_of_one_le hq a]
  have qn:=zero_le_one.trans hq
  have u:OrdinaryWildThreeHalves.energy v≤x:=en.trans b
  refine ⟨bn,?_,?_⟩
  · have h:x≤radCap κ q k:=by
      have z:=le_mul_of_one_le_left nn hq
      unfold radCap;unfold x at *
      linarith only [z,nn]
    exact u.trans (h.trans (by nlinarith only [bn]))
  · have h:=mul_le_mul_of_nonneg_left u (sq_nonneg q)
    have m:=mul_le_mul_of_nonneg_left c (sq_nonneg q)
    have l:=mul_nonneg (sq_nonneg q) nn
    unfold x at h l
    unfold radCap;unfold cap at step
    linarith only [step,h,m,l,mul_nonneg (sq_nonneg q) kk]

theorem envelope [NeZero p] (h:Central P F M κ U η q s)
    (J:Finset (Fin p)):
    let j:=coreIndex J
    let A:=fun i=>F (j i)
    let V:=fitDual P j A
    let v:=dualSum V
    let b:=radCap κ q J.card
    let μ:=joint (padded F s) J
    (∀i l,(∑a,V i a*A l a)=if i=l then 1 else 0) ∧
    4≤b ∧ OrdinaryWildThreeHalves.energy v≤b^2 ∧
    q^2*OrdinaryWildThreeHalves.energy v/2-q*b ≤ log μ:=by
  intro j A V v b μ
  have w:=window h.law h.kp h.up h.fac h.hq h.sq h.lg J
  let R:=blockPopulation P j
  have unit : IsUnit R.det := isUnit_iff_ne_zero.mpr (block_positive P h.law h.kp (ordered J)).det_pos.ne'
  exact ⟨fit_dual A R R⁻¹ (fun _ _=>h.fac _ _) (Matrix.nonsing_inv_mul R unit),
    radius_bounds h.kp h.hq (dualSum_energy V w.en) w.he⟩
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
