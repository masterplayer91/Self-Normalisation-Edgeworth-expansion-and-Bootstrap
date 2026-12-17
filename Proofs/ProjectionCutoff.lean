import ModelDesmoothing
import CdpCount

noncomputable section
namespace SelfNormalized.CutProjection
open Real Filter
open scoped Topology
open SelfNormalized.ProjectionSummation SelfNormalized.Specification SelfNormalized.ProjectedSandwich SelfNormalized.CoarseSample

/-- The intersection depth, cutoff height and Cramér projection rank can be chosen together
*after* the desired precision, without feeding their constants back into the relative exponential base. -/
theorem retained_geometry_constants {q M L C K:ℝ} (hq:2<q) (hM:0≤M) :
    ∃ A Cstar:ℝ,1≤A ∧ 0<Cstar ∧ ∀ᶠ D:ℝ in atTop,
      ∀ {n p:ℕ},0<n→0<p→tailScale n p q≤exp (1-D) →
      let m:=sieveCutoff D (L+1) C K 2
      (m:ℝ)≤A*D ∧ m≤⌈Cstar*(1+log n)⌉₊ ∧
       0≤sampleHeight M p D ∧ sampleHeight M p D≤A*sqrt (ell p)*sqrt D := by
  let u:ℝ:=2*(5*C*(L+1)+momentExponent K (exp 1)+2)
  let η:=endpointDecay M
  have ep:0<η:=endpointDecay_pos hM
  let A:=3+|u|+2/sqrt η
  have ir:0≤2/sqrt η:=by positivity
  have a1:1≤A:=by dsimp [A];linarith [abs_nonneg u]
  let Cstar:=A*(1+q)
  have cp:0<Cstar:=by dsimp [Cstar];positivity
  refine ⟨A,Cstar,a1,cp,?_⟩
  filter_upwards [sample_size_scales hq,eventually_ge_atTop (1:ℝ)] with D sc d1
  intro n p hn hp small m
  have dp:0≤D:=zero_le_one.trans d1
  have ud:0≤|u| *D:=mul_nonneg (abs_nonneg u) dp
  have le:(⌈u*D⌉₊:ℝ)≤|u| *D+1:=by
    have hh:=Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self u) dp)
    exact (by exact_mod_cast hh : (⌈u*D⌉₊:ℝ)≤⌈|u| *D⌉₊).trans (Nat.ceil_lt_add_one ud).le
  have md:(m:ℝ)≤A*D:=by
    change ((1+⌈u*D⌉₊:ℕ):ℝ)≤A*D;push_cast
    dsimp [A];nlinarith only [le,d1,mul_nonneg ir dp]
  have nD:=(sc hn hp small).1
  have l0:0≤log (n:ℝ):=(zero_le_one.trans (sc hn hp small).2.2)
  have ml:(m:ℝ)≤Cstar*(1+log n):=by
    calc _ ≤ A*D:=md
         _ ≤ A*((1+q)*log n):=mul_le_mul_of_nonneg_left nD (zero_le_one.trans a1)
         _ = Cstar*log n:=by dsimp [Cstar];ring
         _ ≤ Cstar*(1+log n):= by apply mul_le_mul_of_nonneg_left _ cp.le;linarith
  have rank:m≤⌈Cstar*(1+log n)⌉₊:=by exact_mod_cast ml.trans (Nat.le_ceil _)
  have e1:1≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have len:ell p+D≤4*(ell p)*D:=by nlinarith only [mul_le_mul_of_nonneg_left d1 (zero_le_one.trans e1),mul_le_mul_of_nonneg_right e1 dp,mul_nonneg (zero_le_one.trans e1) dp]
  have xy:0≤sqrt (ell p)*sqrt D:=by positivity
  refine ⟨md,rank,sqrt_nonneg _,?_⟩
  change sqrt ((ell p+D)/η)≤_
  rw [sqrt_div (by linarith only [e1,d1])]
  have t:sqrt (ell p+D)≤2*sqrt (ell p)*sqrt D:=by
    apply (sqrt_le_iff).mpr;refine ⟨by positivity,?_⟩
    norm_num [mul_pow,sq_sqrt (zero_le_one.trans e1),sq_sqrt dp]
    exact len
  calc _ ≤ (2*sqrt (ell p)*sqrt D)/sqrt η := by gcongr
       _ = (2/sqrt η)*(sqrt (ell p)*sqrt D) := by ring
       _ ≤ A*(sqrt (ell p)*sqrt D) := mul_le_mul_of_nonneg_right (by dsimp [A];linarith [abs_nonneg u]) xy
       _ = _ := by ring

end SelfNormalized.CutProjection
