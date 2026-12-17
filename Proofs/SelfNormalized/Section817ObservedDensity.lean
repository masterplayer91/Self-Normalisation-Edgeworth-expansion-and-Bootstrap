import SelfNormalized.Section817ObservedPair
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
open Section811
open scoped FourierTransform RealInnerProductSpace
variable {k p n m:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s T:ℝ} {h:Vec p→ℝ}

theorem invert [NeZero n] (P:ProbabilityMeasure (Vec p)) (J:Fin k ↪ Fin p)
    (s:ℝ) {v:ℝ≥0} (hv:v≠0) {h:Vec p→ℝ} (hm:Measurable h)
    (it:Integrable (residual n P h J s v)) (y:EuclideanSpace ℝ (Fin k)):
    |densityChange n P J s v h y|≤∫ξ,residual n P h J s v ξ:=by
  let G:=tilted 0 (densityChange n P J s v h)
  have ii:Integrable G:=density_integrable n P J s hv hm
  have x:Continuous (𝓕 G):=VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by exact continuous_inner) ii
  have bd (ξ:EuclideanSpace ℝ (Fin k)):‖𝓕 G ξ‖≤residual n P h J s v ξ:=by
    unfold G;rw [fourier_identity P J s hv hm ξ]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (exp_nonneg _)
  have ff:Integrable (𝓕 G):=it.mono' x.aestronglyMeasurable (ae_of_all _ bd)
  have t:=tilted_pointwise _ _ (density_cont n P J s v hm) ii ff y
  rw [inner_zero_left,neg_zero,exp_zero,one_mul] at t
  exact t.trans (integral_mono ff.norm it bd)

def var (n k:ℕ) (L ρ D:ℝ):ℝ≥0 :=
    ⟨jitter n k L ρ D,by unfold jitter;positivity⟩

theorem var_pos [NeZero n] [NeZero k] (dp:0<T) (ln:0≤L) (ru:ρ<1) :
    var n k L ρ T≠0:=by
  have cp:0<cushion ρ:=by unfold cushion;linarith
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have kp:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have t:0<jitter n k L ρ T:=by unfold jitter;positivity
  exact (show 0<var n k L ρ T from t).ne'

def blockCost (n p k:ℕ) (W L M b ρ:ℝ):=
   4*amount n p k W L M*(fitIntegral k (contraction b ρ/2)+2*25^6)

/-- Actual smoothed densities of the two paired tangent projections at
any point. Both the shift and the projection use the same observations. -/
theorem paired_densities [NeZero n] [NeZero p] [NeZero k] (nn:4≤n)
    (data:dataClass P M κ U) (cr:projectedGap P m b ρ) (sc:Score P h L)
    (J:Fin k ↪ Fin p) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n)
    (bulk:26*k*logSize n p≤contraction b ρ/2*n)
    (wo:1≤W) (ln:0≤L) (mn:0≤M) (sh:|s|≤W*√(logSize n p)) (y:Vec k):
    let v:=var n k L ρ (logSize n p)
    |smoothed P J s v (motion (n:=n) h) y - smoothed P J s v (fun _:Rows n p=>0) y| ≤
      blockCost n p k W L M b ρ:=by
  intro v
  obtain ⟨i,e⟩:=full_integral nn data cr sc J km bp rn ru fit bulk wo ln mn sh
  have vp:v≠0:=var_pos (zero_lt_one.trans_le (logSize_ge_one n p)) ln ru
  have q:=invert P J s vp sc.meas i ((WithLp.equiv 2 _).symm y)
  simpa only [densityChange,Equiv.apply_symm_apply] using q.trans e

theorem block_mass [NeZero n] [NeZero p] [NeZero k] (nn:4≤n)
    (data:dataClass P M κ U) (cr:projectedGap P m b ρ) (sc:Score P h L)
    (J:Fin k ↪ Fin p) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n)
    (bulk:26*k*logSize n p≤contraction b ρ/2*n)
    (wo:1≤W) (ln:0≤L) (mn:0≤M) (sh:|s|≤W*√(logSize n p))
    (A:Set (Vec k)) (fa:volume A≠⊤):
    let v:=var n k L ρ (logSize n p)
    |(∫y in A,smoothed P J s v (motion (n:=n) h) y)-
      ∫y in A,smoothed P J s v (fun _:Rows n p=>0) y| ≤
      blockCost n p k W L M b ρ * volume.real A := by
  intro v
  have vp:v≠0:=var_pos (zero_lt_one.trans_le (logSize_ge_one n p)) ln ru
  have i {R:Rows n p→ℝ} (rm:Measurable R):Integrable (smoothed P J s v R):=
    smDens_integrable _ _ measurable_const (integrable_const _) _ (trial_meas J s rm) vp
  rw [←integral_sub (i (motion_meas n sc.meas)).integrableOn (i measurable_const).integrableOn,
    ←Real.norm_eq_abs]
  haveI:IsFiniteMeasure (volume.restrict A):=⟨by simpa using fa.lt_top⟩
  have bd:=paired_densities nn data cr sc J km bp rn ru fit bulk wo ln mn sh
  refine (norm_integral_le_of_norm_le_const (C:=blockCost n p k W L M b ρ)
    (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs];exact bd y))).trans_eq ?_
  simp [Measure.real,mul_comm]

end OrdinaryWildThreeHalves.EvenFit.Motion
