import SelfNormalized.Section822Center
import SelfNormalized.Section822Size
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
