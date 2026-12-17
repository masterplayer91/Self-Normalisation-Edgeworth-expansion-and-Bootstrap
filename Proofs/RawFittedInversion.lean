import OneSidedProgram
import QuantileCubicRate
open MeasureTheory Real Set Filter
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir OrdinaryCLT EmpiricalCube
open PolynomialBandShift (Frame)

/-- The pre-inversion expansion is evaluated at the Gaussian reference radius.
It concerns full-row resampling from the true centered empirical parent. -/
def rawFittedCDF {p k:ℕ}[NeZero p](F:Frame p k 3)(κ K η b ρ:ℝ):Prop:=
  ∃A C δ:ℝ,0<A ∧ 0<C ∧ 0<δ ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](x:Rows n p),
  LevelFit F x κ K b (A*maxFreq n p) ρ → parentPrice p n (rowFourth x)≤δ →
  ∀a∈Icc η (1-η),
    |(Measure.pi (fun _:Fin n=>(cubeParent x:Measure (Vec p)))).real
       {y|maximum .upper y≤upperScatterRadius (correl (cubeParent x),a)}-
       (a+rawCubic (parentFit (n:=n) (cubeParent x) a))|≤C*parentPrice p n (rowFourth x)

theorem raw_program_from_fitted_cdf (p q:ℕ)(F:Frame (p+1) q 3){κ K η b ρ:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)
    (cdf:rawFittedCDF F κ K (η/2) b ρ):rawUpperProgram F κ K η b ρ:=by
  obtain ⟨A,C,δ,ap,cp,dp,ce⟩:=cdf
  have e2:=half_pos ep
  have h2:η/2≤1/2:=by linarith only [eu]
  obtain ⟨d,H,d0,hp,inv⟩:=actual_raw_cutoff p kp Kp e2 h2
  let τ:=min δ (min (d/(2*C)) ((d/2)^2))
  have τp:0<τ:=lt_min dp (lt_min (div_pos d0 (mul_pos (by norm_num) cp)) (sq_pos_of_pos (half_pos d0)))
  refine ⟨A,H*(C+1),τ,ap,by positivity,τp,?_⟩
  filter_upwards [ce] with n raw
  intro inst x fit small a ac
  let Q:=cubeParent x
  let ε:=parentPrice (p+1) n (rowFourth x)
  let T:Tensor3 (p+1):=(sqrt (n:ℝ))⁻¹ • parentThird Q
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have xp:0≤rowFourth x:=by unfold rowFourth;positivity
  have pos:0<ε:=by dsimp only [ε,parentPrice];positivity
  have cd:ε≤δ:=small.trans (min_le_left ..)
  have cd1:ε≤d/(2*C):=small.trans ((min_le_right ..).trans (min_le_left ..))
  have cd2:ε≤(d/2)^2:=small.trans ((min_le_right ..).trans (min_le_right ..))
  have vpos:0<C*ε:=mul_pos cp pos
  have tsq:‖T‖^2≤ε:=scaled_skew_budget Q fit.standard fit.moment
  have bound:C*ε+‖T‖≤d:=by
    have cb:ε*(2*C)≤d:=(le_div_iff₀ (by positivity)).mp cd1
    have tb:‖T‖≤d/2:=(sq_le_sq₀ (norm_nonneg _) (half_pos d0).le).mp (tsq.trans cd2)
    nlinarith only [tb,cb]
  have posu(j):0<varianceScale x j:=lt_of_lt_of_le (by norm_num) (fit.scale j).1
  have mid:a∈Icc (2*(η/2)) (1-2*(η/2)):=by simpa only [show 2*(η/2)=η by ring] using ac
  have ac':a∈Icc (η/2) (1-η/2):=⟨by linarith only [ep,ac.1],by linarith only [ep,ac.2]⟩
  have box: (correl Q,a)∈spectralClass (p+1) κ K (η/2) 1:=center_spectral_class Q fit.standard (three_of_four Q fit.moment) fit.spectral e2 ac'
  have z:=inv x _ posu (correl Q) T a (C*ε) box mid vpos bound (raw x fit cd)
  apply z.trans
  have h:=mul_le_mul_of_nonneg_left tsq hp.le
  nlinarith only [h]
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.raw_program_from_fitted_cdf
