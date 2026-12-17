import SelfNormalized.Section840CoreWindow
import SelfNormalized.Section840ChooseJitter
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildCountSupport.Specification (correl)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

namespace EvenFit.Motion
theorem jitter_window [NeZero k] [NeZero n] [NeZero p] (ln:0≤L) (ru:ρ<1)
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n):
    window k n p L b ρ (cutoff n k L ρ (logSize n p)) := by
  have kp:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have cp:0<cushion ρ:=by unfold cushion;linarith
  refine ⟨fit,le_of_eq ?_⟩
  unfold cutoff;field_simp


end EvenFit.Motion
end OrdinaryWildThreeHalves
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
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

variable {K E v S:ℝ} [NeZero n] [NeZero p]

def delta (n p k:ℕ) (K E c L M a v S:ℝ) (ξ:EuclideanSpace ℝ (Fin k)) :=
  costK n p k K E c L M * Motion.major a v S n ξ / exp (-(2*π^2*v*‖ξ‖^2))


theorem delta_integral [NeZero k] (kn:0≤K) (ln:0≤L) (mn:0≤M) (en:0≤E)
    (rn:0≤ρ) (ru:ρ<1) (ap:0<a) (bulk:26*k*logSize n p≤a*n) (c:ℝ) :
    let v:=Motion.jitter n k L ρ (logSize n p)
    let S:=Motion.cutoff n k L ρ (logSize n p)
    let g:=fun ξ:EuclideanSpace ℝ (Fin k)=>
      delta n p k K E c L M a v S ξ * exp (-(2*π^2*v*‖ξ‖^2))
    0<v ∧ 0≤S ∧ Integrable g ∧ (∫ξ,g ξ) ≤ integralK n p k K E c L M a := by
  intro v S g
  have kp:=NeZero.pos k
  have dp:=logSize_ge_one n p
  have dp':=zero_lt_one.trans_le dp
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have nd:log n≤logSize n p:=by
    have pl:=log_nonneg (by exact_mod_cast NeZero.pos p : (1:ℝ)≤p)
    unfold logSize;linarith
  have f:=jitter_floor (n:=n) (k:=k) dp ln rn ru nd
  have vp:0<v:=lt_of_lt_of_le (by unfold fitVariance;simp;positivity) f
  have tn:0≤S:=by unfold S Motion.cutoff;positivity
  have price:=Motion.price_le dp'.le kp f bulk (jitter_eq dp' ln ru).symm.le
  obtain ⟨i,e⟩:=major_integral ap vp S n k
  have eq:g = fun ξ=>costK n p k K E c L M * Motion.major a v S n ξ:=by
    funext ξ;unfold g delta;rw [div_mul_cancel₀ _ (exp_pos _).ne']
  rw [eq]
  refine ⟨vp,tn,i.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (e.trans price) (costK_nn _ _ _ kn en c ln mn)


theorem delta_nn (n:ℕ) (kn:0≤K) (en:0≤E) (ln:0≤L) (mn:0≤M) (c a v S:ℝ)
    (ξ:EuclideanSpace ℝ (Fin k)) :
    0≤delta n p k K E c L M a v S ξ := by
  have q:=costK_nn n p k kn en c ln mn
  unfold delta Motion.major fitDelta fitGauss fitAbsorb
  positivity

end OrdinaryWildThreeHalves.EvenFit.Signed
end
