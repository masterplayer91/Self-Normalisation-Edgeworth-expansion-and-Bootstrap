import SelfNormalized.Section818Cover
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

theorem charge_finset {Ω ι:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {r:ℝ} (f:ι→Ω→ℝ) (S:Finset ι) (h:∀i,Charge μ (f i) r):
    Charge μ (fun x=>∑i∈S,f i x) (S.card*r):=by
  refine ⟨Finset.measurable_sum _ fun i _=>(h i).meas,fun x=>sum_nonneg (fun i _=>(h i).nn x),
    integrable_finset_sum _ fun i _=>(h i).int,?_⟩
  rw [integral_finset_sum _ (fun i _=>(h i).int)]
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=S) fun i _=>(h i).est)

/-- A measurable envelope for the supremum of the conditional expansion
error on the entire central region. Includes random thresholds, even if
the threshold and the array are dependent. -/
theorem uniform_gram_CDF {η β u γ:ℝ} (h:Parameters ν B η β M κ U u γ)
    (cp:0<c) (cu:c≤1/8):
    ∃K:ℝ,0<K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∃W:Rows n p→ℝ,Charge (sample P n) W (K*(logSize n p^3/n)) ∧
    ∀x:Rows n p, ∀ t:ℝ,curve A t∈Icc η (1-η) →
      |wildCDF ν t x-gramProbability P A c x t|≤W x:=by
  obtain ⟨K,d,Z,z,V,Y,J,kp,dp,_,_,_,_,_,main⟩:=conditional_gram_expansion h cp cu
  obtain ⟨S,covers⟩:=finite_levels (η:=η) dp
  refine ⟨1+S.card*(2*K),by positivity,?_⟩
  intro n p _ _ P A data fac
  let r:=logSize n p^3/n
  have rn:0≤r:=by unfold r;rw [←rate_squared];positivity
  let μ:=sample P n
  have local_bound(b:Icc η (1-η)):
      ∃W:Rows n p→ℝ,Charge μ W (2*(K*r)) ∧
        ∀x t, |curve A t-b|≤d → |wildCDF ν t x-gramProbability P A c x t|≤W x:=by
    let s:=factorRadius A b
    have fh:curve A s=b:=reference_level P A data.std fac h.eta_pos b.2
    obtain ⟨E,ee,charge,out⟩:=main n p P A data fac s (by rw [fh];exact b.2)
    obtain ⟨g,gc,large,bad⟩:=charge_bad ee charge
    refine ⟨g,gc,?_⟩
    intro x t ht
    have q:=clamp_distance (y:=gramRank P A c x t) (SelfNormalized.WildCube.wildCDF_mem ν t x)
    by_cases hx:x∈E
    · exact q.trans ((min_le_left ..).trans (bad x hx))
    · exact q.trans ((min_le_right ..).trans (((out x hx t (by rw [fh];exact ht)).2).trans (large x)))
  choose W cost bound using local_bound
  have u:=charge_finset W S cost
  refine ⟨_,⟨u.meas,u.nn,u.int,u.est.trans ?_⟩,?_⟩
  · change (S.card:ℝ)*(2*(K*r))≤(1+S.card*(2*K))*r
    linarith only [rn]
  · intro x t ct
    obtain ⟨b,hb,hit⟩:=covers (curve A t) ct
    exact (bound b x t hit).trans (single_le_sum (f:=fun i=>W i x) (fun i _=>(cost i).nn x) hb)

end OrdinaryWildThreeHalves.EvenFit
