import SelfNormalized.Section821Mask
import SelfNormalized.Section821All
import SelfNormalized.Section819FixedLocal
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildOrthantGeometry (bil)
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
theorem selection_cross {N:ℝ} (h:Parameters ν B η β M κ U u γ)
    (cp:0<c) (cu:c≤1/8) (nn:0≤N) (V:ℝ) (gn₀:0≤G):
    ∃K:ℝ,0<K ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    (sample P n).real {x|edge P D₀ a₀ s x≤N*selectionCost P A c s κ U V x}
      ≤K*(logSize n p^3/n):=by
  let z:=maskZ κ U
  let B₀:=maskFactor κ U V
  let J:=1+2*N*B₀
  have zn:0≤z:=maskZ_nn κ U
  have pn:0≤B₀:=mask_factor_nn h.lower U V
  have j1:1≤J:=le_add_of_nonneg_right (by positivity)
  have jp:=zero_le_one.trans j1
  obtain ⟨L,lp,mg⟩:=mask_crossing h zn cp cu jp gn₀
  obtain ⟨F,fp,aw⟩:=cost_all h (mul_nonneg jp zn) 1 gn₀
  refine ⟨L+F,by positivity,?_⟩
  intro n p _ _ P A data fac s central D₀ a₀ size₀
  have m:=mg n p P A data fac s central D₀ a₀ size₀
  have a:=aw n p P A data fac s central D₀ a₀ size₀
  rw [←rate_squared,add_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans (add_le_add m a))
  intro x bad
  by_contra e
  have g: J*(maskBill A s z c x+rate n p^2)<edge P D₀ a₀ s x:=
    not_le.mp (fun i=>e (Or.inl i))
  have f: J*allWidth n P A s z 1 x < edge P D₀ a₀ s x :=
    (up_width P A s 1 x zn j1).trans_lt (not_le.mp (fun i=>e (Or.inr i)))
  have v:0≤allWidth n P A s z 1 x:=sum_nonneg fun _ _=>
    mul_nonneg (weight_nn zn ..) (width_nn ..)
  have q:0≤maskBill A s z c x:=sum_nonneg fun _ _=>
    mul_nonneg (weight_nn zn ..) (by split <;>simp)
  have h₁:=(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (rate n p)))
    jp).trans_lt g
  change edge P D₀ a₀ s x≤N*(B₀*(maskBill A s z c x+allWidth n P A s z 1 x)) at bad
  unfold J at h₁ f
  linarith only [bad,h₁,f,v,q]


end OrdinaryWildThreeHalves.EvenFit.Moving
