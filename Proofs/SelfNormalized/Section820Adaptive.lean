import SelfNormalized.Section820Changed
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)



/-- A population bound for the entries over the central Gaussian levels.
The bound is local in the target level, uniform over its neighborhood. -/
def controlsPrice (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (a d:ℝ) (H:Table p):Prop:=
  ∀t:ℝ,|curve A t-a|≤d → ∀i j,|priceTable n P A Finset.univ t i j|≤|H i j|

def priceMass (H:Table p):=∑i,∑j,|H i j|
theorem price_mass_nn (H:Table p):0≤priceMass H:=
  sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _

theorem price_scale {N:ℝ} (nn:0≤N) (H:Table p):
    priceMass (fun i j=>N*H i j)=N*priceMass H:=by
  simp only [priceMass,abs_mul,abs_of_nonneg nn,mul_sum]

theorem linear_dom {P:ProbabilityMeasure (Vec p)}
    {A:Matrix (Fin p) (Fin p) ℝ} {a d N:ℝ} {H:Table p}
    (h:controlsPrice n P A a d H) (nn:0≤N) (ht:|curve A t-a|≤d) (X:Table p):
    N*|contraction (priceTable n P A Finset.univ t) X| ≤
      ∑i,∑j,|N*H i j| * |X i j|:=by
  unfold contraction
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) nn).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) nn).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_mul,abs_of_nonneg nn,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h t ht i j) (abs_nonneg _)) nn

theorem price_switch (h:Parameters ν B η β M κ U u γ):
    ∃K N d:ℝ,0<K ∧ 1≤N ∧ 0<d ∧ d≤η/2 ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),∀H:Table p, controlsPrice n P A a d H →
    (sample P n).real (changed ν a (factorRadius A a)) ≤
      K*(logSize n p^3/n)+(sample P n).real
        {x|FineStrip.boundary (factorRadius A a) x≤∑i,∑j,|N*H i j| * |gramDiff P x i j|}:=by
  obtain ⟨K,N,d,kp,n1,dp,du,f⟩:=changed_linear h
  refine ⟨K,N,d,kp,n1,dp,du,?_⟩
  intro n p _ _ P A data fac a ha H ctl
  obtain ⟨E,ee,out⟩:=f n p P A data fac a ha
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans (add_le_add ee le_rfl))
  intro x hx
  by_cases e:x∈E
  · exact Or.inl e
  obtain ⟨ht,pr⟩:=out x e hx
  exact Or.inr (pr.trans (linear_dom ctl (zero_le_one.trans n1) ht _))

end OrdinaryWildThreeHalves.EvenFit
