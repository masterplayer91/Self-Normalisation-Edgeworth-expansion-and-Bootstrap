import SelfNormalized.Section818Full
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
open SelfNormalized.WildCube (reference_level curve_mono wildCDF_mono fitted signedError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube.Observed.Calibration (Active calibration inactive_cdf)

theorem local_interval {η:ℝ} (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃ d:ℝ, 0<d ∧ d≤η/2 ∧ ∀ (p:ℕ) [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) {M κ:ℝ},
    dataClass P M κ U →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀ s:ℝ,curve A s∈Icc η (1-η) → ∀t:ℝ, |curve A t - curve A s| ≤ d →
    curve A t∈Icc (η/2) (1-η/2) ∧ 0<t ∧ |min s t-s| * (1+|s|) ≤ 1 :=by
  obtain ⟨C,cp,inv⟩:=TwoSided.inverse up (half_pos ep) (by linarith)
  let H:=gaussianSaddleCap (η/2)
  have hp:0≤H:=sqrt_nonneg _
  let d:=min (η/2) (1/((1+H)*C))
  refine ⟨d,by unfold d;positivity,min_le_left ..,?_⟩
  intro p _ P A M κ data fac s hs t ht
  have du:d≤η/2:=min_le_left ..
  have ct:curve A t∈Icc (η/2) (1-η/2):=by
    constructor <;> linarith only [hs.1,hs.2,(abs_le.mp ht).1,(abs_le.mp ht).2,du]
  have cs:curve A s∈Icc (η/2) (1-η/2):=by
    constructor <;> linarith only [hs.1,hs.2,ep]
  refine ⟨ct,?_,?_⟩
  · let b:=η/4
    have hit:curve A (factorRadius A b)=b:=reference_level P A (gaussian_class_from_data P data).1 fac
      (show 0<b by unfold b;positivity) ⟨le_rfl,by unfold b;linarith⟩
    have pos:=radius_nonneg A (show 0<b by unfold b;positivity)
       (show curve A (factorRadius A b)∈Icc b (1-b) by rw [hit];exact ⟨le_rfl,by unfold b;linarith⟩)
    apply lt_of_le_of_lt pos
    exact lt_of_not_ge (fun bad=>by
      have z:=(curve_mono A bad).trans_eq hit
      unfold b at z
      linarith only [z,ct.1,ep])
  rcases le_total s t with st|ts
  · simp [min_eq_left st]
  have rs:1≤rootDim p:=by
    simpa only [sqrt_one] using sqrt_le_sqrt (le_add_of_nonneg_right (b:=log p)
      (a:=(1:ℝ)) (log_natCast_nonneg p))
  have u:|s| ≤ H*rootDim p:=by
    simpa only [logSize,Nat.cast_one,log_one,add_zero,rootDim,H] using
      (gaussian_central_absolute (n:=1) P A data fac (half_pos ep) (by linarith)
        (Move.central_abs A ep hs))
  have price:rootDim p*(s-t)≤C*d:=(inv p P A data fac ts ct cs).trans
    (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp ht).1]) cp.le)
  rw [min_eq_right ts,abs_of_nonpos (sub_nonpos.mpr ts),neg_sub]
  calc
    _ ≤ (s-t)*(rootDim p+H*rootDim p):=mul_le_mul_of_nonneg_left (add_le_add rs u) (sub_nonneg.mpr ts)
    _ = (1+H)*(rootDim p*(s-t)):=by ring
    _ ≤ (1+H)*(C*d):=mul_le_mul_of_nonneg_left price (by positivity)
    _ ≤ 1:=by
      rw [←mul_assoc,mul_comm]
      exact (le_div_iff₀ (by positivity:0<(1+H)*C)).mp (min_le_right ..)

end OrdinaryWildThreeHalves.EvenFit
