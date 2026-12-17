import RankStagePropagation
open MeasureTheory Real Set Filter
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir EmpiricalEndpoint
open PolynomialBandShift (Frame)

theorem raw_sample_single {p q:ℕ}[NeZero p](F:Frame p q 3){κ K η b ρ:ℝ}
    (raw:rawUpperProgram F κ K η b ρ):sampleProgram F κ K η b ρ false:=raw

/-- Push the genuine one-sided ordinary coverage and raw quantile expansions
through the finite nested bootstrap at each fitted parent, with an explicit
small-price guard at the exact point of inversion. -/
theorem double_sample_program {p q:ℕ}(F:Frame (p+1) q 3){κ K η b ρ:ℝ}(ep:0<η)(eu:η≤1/2)(kp:0<κ)(Kp:0<K)
    (single:parentProgram F κ K (η/2) b ρ 4 false)(raw:rawUpperProgram F κ K (η/2) b ρ):
    sampleProgram F κ K η b ρ true:=by
  obtain ⟨A,H,d,ap,hp,dp,ordinary⟩:=single
  obtain ⟨B,C,e,bp,cp,em,cond⟩:=raw
  let J:=max H C
  have J0:0≤J:=hp.le.trans (le_max_left ..)
  obtain ⟨f,V,fp,vp,invert⟩:=actual_double_cubic p ep eu kp Kp J0
  refine ⟨max A B,V,min d (min e f),lt_max_of_lt_left ap,vp,lt_min dp (lt_min em fp),?_⟩
  filter_upwards [ordinary,cond] with n one inner
  intro inst x data small a ac
  let P:=cubeParent x
  let ε:=parentPrice (p+1) n (rowFourth x)
  have nn:0≤EmpiricalCube.maxFreq n (p+1):=by unfold EmpiricalCube.maxFreq;positivity
  have Fa:=level_band_cut (mul_le_mul_of_nonneg_right (le_max_left A B) nn) data
  have Fb:=level_band_cut (mul_le_mul_of_nonneg_right (le_max_right A B) nn) data
  have price:0≤rowFourth x:=by unfold rowFourth;positivity
  have e0:0≤ε:=price_nonneg price
  have da:ε≤d:=small.trans (min_le_left ..)
  have eb:ε≤e:=small.trans ((min_le_right ..).trans (min_le_left ..))
  have ff:ε≤f:=small.trans ((min_le_right ..).trans (min_le_right ..))
  have singleEst:=one P price data.standard data.moment data.spectral Fa.window (level_fit_support data) da
  have single'(u:ℝ)(uc:u∈Icc (η/2) (1-η/2)):|coverage P (empiricalSingle (n:=n) .upper) u-
      (u+biasCubic (parentFit (n:=n) P u))|≤J*ε:=
    (singleEst u uc).trans (mul_le_mul_of_nonneg_right (le_max_left ..) e0)
  have raw'(u:ℝ)(uc:u∈Icc (η/2) (1-η/2)):|cutoff empirical .upper x u-
      (upperScatterRadius (correl P,u)+quantCubic (parentFit (n:=n) P u))|≤J*ε:=
    (inner x Fb eb u uc).trans (mul_le_mul_of_nonneg_right (le_max_right ..) e0)
  exact invert x price data.standard data.moment data.spectral (fun j=>by linarith only [(data.scale j).1]) ff single' raw' a ac

/-- Composes two parent-to-child regularity transfers, using the signed
coverage expansion once to calibrate and once to evaluate the result. -/
theorem nested_parent_program (p q:ℕ)(F:Frame (p+1) q 3){η κ K b ρ D:ℝ}
    (ep:0<η)(eu:η≤1/2)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0<D)
    (raw:∀κ K η b ρ:ℝ,0<κ→0<K→0<η→η≤1/2→0<b→0≤ρ→ρ<1 → rawUpperProgram F κ K η b ρ)
    (joint:∀κ K η b ρ D J:ℝ,0<κ→0<K→0<η→η≤1/2→0<b→0≤ρ→ρ<1→0<D→0≤J→∀flag,
      fittedProgramKernel F κ K η b ρ D J flag):
    parentProgram F κ K η b ρ D true:=by
  apply propagate_stage F kp bp r0 r1 true _ (fun J jn=>joint κ K η b ρ D J kp Kp ep eu bp r0 r1 dp jn true)
  intro c u cp u0 ul
  have k1:=half_pos kp
  have k2:=add_pos Kp (half_pos kp)
  have h1:=half_pos ep
  have h2:η/2≤1/2:=by linarith only [eu]
  apply double_sample_program F ep eu k1 k2 _ (raw _ _ _ _ _ k1 k2 h1 h2 cp u0 ul)
  apply propagate_stage F k1 cp u0 ul false _ (fun J jn=>joint _ _ _ _ _ 4 J k1 k2 h1 h2 cp u0 ul (by norm_num) jn false)
  intro c₂ u₂ cp₂ u₂0 u₂1
  exact raw_sample_single F (raw _ _ _ _ _ (half_pos k1) (add_pos k2 (half_pos k1)) h1 h2 cp₂ u₂0 u₂1)
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.nested_parent_program
