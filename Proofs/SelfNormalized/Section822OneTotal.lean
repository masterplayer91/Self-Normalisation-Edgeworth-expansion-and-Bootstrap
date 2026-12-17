import SelfNormalized.Section820SpikePath
import SelfNormalized.Section822OneCharge
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

theorem spike_total4 { L a C:ℝ} (an:0≤M) (ap:0<a) (au:a≤1/2) (cn:0≤C) :
    ∃K:ℝ,0<K ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U → rate n p ≤deletionRadius4 (L^4*(exp (2*C)*M)) a →
    Charge (sample P n) (spikeSum L a C) (K*(logSize n p^3/n)):=by
  obtain ⟨K,kp,h⟩:=spike_charge4 (L:=L) (M:=M) (κ:=κ) (U:=U) an ap au cn
  refine ⟨C*K+1,by positivity,?_⟩
  intro n p _ _ P data ru
  let f:=fun j:Fin p=>markPay (n:=n) L a C j
  let D:=logSize n p
  let r:=logSize n p^3/n
  let m:=K*(D^2/n)
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have hf(j):Charge (sample P n) (f j) m:=h n p P data ru j
  have g:Charge (sample P n) (fun x=>∑j,f j x) (p*m):=by
    refine ⟨Finset.measurable_sum _ fun j _=>(hf j).meas,
      fun x=>sum_nonneg fun j _=>(hf j).nn x,integrable_finset_sum _ fun j _=>(hf j).int,?_⟩
    rw [integral_finset_sum _ (fun j _=>(hf j).int)]
    exact (sum_le_sum (s:=univ) (fun j _=>(hf j).est)).trans_eq (by simp)
  have q:=g.mul (show 0≤C*D/(p:ℝ) by unfold D;positivity)
  refine ⟨q.meas,q.nn,q.int,q.est.trans ?_⟩
  have dd:0<D:=dp
  change C*D/(p:ℝ)*(p*m)≤(C*K+1)*r
  have eq:C*D/(p:ℝ)*(p*m)=C*K*r:=by
    rw [←mul_assoc,div_mul_cancel₀ _ pp.ne']
    unfold m r D
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by unfold r;positivity)

end OrdinaryWildThreeHalves.EvenFit.One
