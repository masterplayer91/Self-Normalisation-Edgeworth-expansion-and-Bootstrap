import SelfNormalized.Section820Spike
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

open Drop

def markPay (L a C:ℝ) (j:Fin p) : Rows n p→ℝ:=
  {x|amplify L x∈omittedColumn a j}.indicator (fun x=>exp (C*spikePrice x j))

def spikeSum (L a C:ℝ) (x:Rows n p):= C*logSize n p/(p:ℝ) * ∑j,markPay L a C j x

theorem mark_pay_nn (L a C:ℝ) (j:Fin p) (x:Rows n p):0≤markPay L a C j x:=
  indicator_nonneg (fun _ _=>exp_nonneg _) _

theorem spike_sum_dominates [NeZero n] [NeZero p] {b₀ b a C s:ℝ}
    (ap:0<a) (ab:a≤b) (ao:a≤b₀) (bu:b≤1/2) (ou:b₀≤1/2)
    (bn:0≤B) (cn:0≤C) (ru:rate n p≤1) (x:Rows n p) (w:Vec n) (hw:∀i,|w i|≤B)
    (bound:∀j:Fin p,(p:ℝ)*(sample ν n).real
       {v|s≤column (resample (resample x w) v) j} ≤ C*logSize n p*exp (C*spikePrice x j)):
    refitDrop ν b₀ b s (x,w) ≤ spikeSum (Drop.stretch a B) a C x:=by
  let L:=Drop.stretch a B
  let F:=fun j=>{v:Vec n|amplify L x∈omittedColumn a j ∧ s≤column (resample (resample x w) v) j}
  have sub:Prod.mk (x,w) ⁻¹' refitEvent b₀ b s ⊆ ⋃j,F j:=by
    rintro v ⟨j,hj,hi⟩
    apply Set.mem_iUnion.mpr
    refine ⟨j,?_,hi⟩
    by_contra k
    have both:=Finset.mem_inter.mp (masks ap ab ao bu ou bn ru x w hw ((mem_keep a (amplify L x) j).mpr k))
    exact hj.elim ((mem_keep ..).mp both.1) ((mem_keep ..).mp both.2)
  refine le_trans ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le F)) ?_
  rw [spikeSum,mul_sum]
  apply sum_le_sum
  intro j _
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  by_cases h:amplify L x∈omittedColumn a j
  · rw [markPay,indicator_of_mem (show x∈{z|amplify L z∈omittedColumn a j} from h)]
    refine le_trans (measureReal_mono (fun v hv=>hv.2 : F j⊆
      {v|s≤column (resample (resample x w) v) j})) ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast NeZero.pos p : 0<(p:ℝ)),mul_comm]
    exact bound j
  · have e:F j=∅:=by ext; simp [F,h]
    rw [e,measureReal_empty]
    exact mul_nonneg (by positivity) (mark_pay_nn ..)

end OrdinaryWildThreeHalves.EvenFit.One
