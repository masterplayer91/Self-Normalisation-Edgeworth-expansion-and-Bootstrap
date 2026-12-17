import Wild45.Lift
import Wild45.RankFit
import Wild45.Ordinary
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

namespace Design
/- Quantile consistency with moving levels and a continuous change of coordinate.
Only CDF evaluations in a neighborhood of the limiting quantile enter. -/
theorem bracket_limit (f : Design → ℝ) (L : Design → ℝ → ℝ) (b : Design → ℝ)
    (B J : ℝ → ℝ) (j : Continuous J) (g : StrictMono B)
    (lb : Tendsto b (near u) (𝓝 (B t)))
    (approx : ∀ᶠ y in 𝓝 t, Tendsto (fun p => L p y) (near u) (𝓝 (B y)) ∧
      ∀ᶠ z in 𝓝 t, ∀ p, L p y < b p → b p ≤ L p z → J y ≤ f p ∧ f p ≤ J z) :
    Tendsto f (near u) (𝓝 (J t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have window := (j.tendsto t).eventually (Metric.ball_mem_nhds _ ep)
  have left : ∀ᶠ y in 𝓝[<] t,y < t := self_mem_nhdsWithin
  have right : ∀ᶠ y in 𝓝[>] t,t < y := self_mem_nhdsWithin
  obtain ⟨y,yl,wy,ly,br⟩ := (left.and ((window.and approx).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨z,zr,wz,⟨lz,_⟩,bz⟩ :=
    (right.and ((window.and (approx.and br)).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [ly.eventually_lt lb (g yl),lb.eventually_lt lz (g zr)] with p l r
  obtain ⟨a,c⟩ := bz p l r.le
  rw [Real.dist_eq,abs_lt] at wy wz
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem valid_Q (T : Target) (m : Weight ν) (u : ℝ) (hp : 0 < base T t) :
    valid T (Q T ν u t) := by
  intro h;subst T;exact Qpos m u hp

theorem cutoff_limit (T : Target) (m : Weight ν) (u : ℝ) (hp : 0 < base T t)
    {b : Design → ℝ} (h : Tendsto b (near u) (𝓝 (base T t))) :
    Tendsto (fun p => cutoff (wild ν) T p.X (b p)) (near u) (𝓝 (Q T ν u t)) := by
  refine bracket_limit (t:=Q T ν u t) _ (fun p => firstT T ν p.X) b
    (C T ν u) id continuous_id (Cmono T m u) (by rwa [C_Q T m]) ?_
  filter_upwards [valid_near (valid_Q T m u hp)] with y hy
  exact ⟨first_limit T m u hy,Eventually.of_forall (fun _ p l r =>
    inf_bracket (first_mono T ν p.X) l r)⟩

theorem direct_limit (T : Target) (m : Weight ν) (u : ℝ) (hp : 0 < base T t) :
    Tendsto (fun p => cutoff (wild ν) T p.X (base T t)) (near u) (𝓝 (Q T ν u t)) :=
  cutoff_limit T m u hp (b:=fun _ => base T t) tendsto_const_nhds
end Design

end Wild45
