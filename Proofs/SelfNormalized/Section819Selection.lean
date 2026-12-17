import SelfNormalized.Section819Unmask
import SelfNormalized.Section818LargeScale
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

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)

theorem selection_charge (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8) (V:ℝ):
    ∃K:ℝ,0<K ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    Charge (sample P n) (selectionCost P A c s κ U V) (K*(logSize n p^3/n)):=by
  have zn:=maskZ_nn κ U
  have pn:=mask_factor_nn h.lower U V
  obtain ⟨L,lp,mg⟩:=mask_charge h zn cp cu
  obtain ⟨F,fp,aw⟩:=mean_all h zn 1
  refine ⟨1+maskFactor κ U V*(L+F),by positivity,?_⟩
  intro n p _ _ P A data fac s central
  have v:=((mg n p P A data fac s central).add (aw n p P A data fac s central)).mul pn
  rw [←add_mul,←mul_assoc,rate_squared] at v
  have rn:0≤logSize n p^3/n:=by rw [←rate_squared]; positivity
  exact ⟨v.meas,v.nn,v.int,v.est.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) rn)⟩

theorem selection_cross {N:ℝ} (h:Parameters ν B η β M κ U u γ)
    (cp:0<c) (cu:c≤1/8) (nn:0≤N) (V:ℝ):
    ∃K:ℝ,0<K ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    (sample P n).real {x|FineStrip.boundary s x≤N*selectionCost P A c s κ U V x}
      ≤K*(logSize n p^3/n):=by
  let z:=maskZ κ U
  let B₀:=maskFactor κ U V
  let J:=1+2*N*B₀
  have zn:0≤z:=maskZ_nn κ U
  have pn:0≤B₀:=mask_factor_nn h.lower U V
  have j1:1≤J:=le_add_of_nonneg_right (by positivity)
  have jp:=zero_le_one.trans j1
  obtain ⟨L,lp,mg⟩:=mask_crossing h zn cp cu jp
  obtain ⟨F,fp,aw⟩:=cost_all h (mul_nonneg jp zn) 1
  refine ⟨L+F,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  have m:=mg n p P A data fac s central
  have a:=aw n p P A data fac s central
  rw [←rate_squared,add_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans (add_le_add m a))
  intro x bad
  by_contra e
  have g: J*(maskBill A s z c x+rate n p^2)<FineStrip.boundary s x:=
    not_le.mp (fun i=>e (Or.inl i))
  have f: J*allWidth n P A s z 1 x < FineStrip.boundary s x :=
    (up_width P A s 1 x zn j1).trans_lt (not_le.mp (fun i=>e (Or.inr i)))
  have v:0≤allWidth n P A s z 1 x:=sum_nonneg fun _ _=>
    mul_nonneg (weight_nn zn ..) (width_nn ..)
  have q:0≤maskBill A s z c x:=sum_nonneg fun _ _=>
    mul_nonneg (weight_nn zn ..) (by split <;>simp)
  have h₁:=(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (rate n p)))
    jp).trans_lt g
  change FineStrip.boundary s x≤N*(B₀*(maskBill A s z c x+allWidth n P A s z 1 x)) at bad
  unfold J at h₁ f
  linarith only [bad,h₁,f,v,q]

end OrdinaryWildThreeHalves.EvenFit
