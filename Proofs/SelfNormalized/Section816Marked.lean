import SelfNormalized.Section816TailWeight
import SelfNormalized.Section816TailMean
import SelfNormalized.Section814ColTail
import SelfNormalized.Section814CorrData

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Tail
variable {n p:ℕ}
set_option maxHeartbeats 2200000

/-- The parent event is independent of both weight vectors. -/
def dataBad (P:ProbabilityMeasure (Vec p)) (H:ℝ) : Set (Rows n p) :=
  ⋃ j:Fin p,centerGramBad P j H

theorem data_price [NeZero n] (P:ProbabilityMeasure (Vec p)) {H:ℝ} (ho:1≤H) :
    (sample P n).real (dataBad P H) ≤
      p*(6*exp (-(n:ℝ)*(1/8:ℝ)^2/(16*(H^2)^2))) := by
  unfold dataBad
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (s:=univ) fun j _=>centerGramBad_prob (n:=n) P j ho).trans_eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The two exceptional probabilities and a single envelope valid simultaneously
for all marked columns, all marking thresholds, and all allowed tail levels. -/
theorem two_stage {H₀ B:ℝ} (ho:1≤H₀) (bt:1≤B) :
    ∃δ C c:ℝ,0<δ ∧ 0≤C ∧ 0<c ∧
    ∀{n p:ℕ} [NeZero n] (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
      {M κ K:ℝ},weightClass ν B → dataClass P M κ K → M/H₀^2≤1/8 →
    (sample P n).real (dataBad P H₀) ≤ p*(6*exp (-(n:ℝ)*(1/8:ℝ)^2/(16*(H₀^2)^2))) ∧
    ∀x:Rows n p,x∉dataBad P H₀ →
      (sample ν n).real (bad B H₀ x) ≤ p * (4*exp (-(c*n))) ∧
      ∀τ s H:ℝ,1≤s → H₀≤H → (1+s)*((2/√n)*(1+inflated B H))≤δ →
      cost C s n*(1+inflated B H^3)≤2 →
      MarkedTailEnvelope ν x τ s (bad B H₀ x) (envelope B C s H x) := by
  have bn := zero_le_one.trans bt
  obtain ⟨δ,C,dp,cn,mills⟩:=bounded_design_mills_ordinary bt
  obtain ⟨c,cp,z⟩:=weight_price ho bn
  refine ⟨δ,C,c,dp,cn,cp,?_⟩
  intro n p _ P ν M κ K wt data loss
  refine ⟨data_price P ho,?_⟩
  intro x hx
  refine ⟨z ν wt x,?_⟩
  intro τ s H so nest cap small w hw j _
  obtain ⟨wo,q,l⟩:=outside hw j
  exact outer_bound ν bn cn (mills ν wt) P j ho nest loss data x
    (fun h=>hx (mem_iUnion.mpr ⟨j,h⟩)) w wo q l so cap small

theorem total [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) {M κ K η s M₆ τ L H B C:ℝ} (data:dataClass6 P M κ K M₆)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (Kp:0<K) (ep:0<η) (central:η≤gaussianMaxCDF A s)
    (pos:0<τ) (hp:0<H) (bn:0≤B) (cn:0≤C) (sn:0≤s)
    (budget:max 2 (coeff B (cost C s n)*(1+H^3))≤L):
    let a:=coeff B (cost C s n)
    let z:=exp ((n:ℝ)*exp L*(2*M/H^4+a*(2+M)))
    (∑j:Fin p,∫x in {x|marked x τ j}, envelope B C s H x j ∂sample P n) ≤
      exp (((2:ℝ)^K-1)*(-log η)) * (2*(1+C)/normalTailConstant) *
      (z * (n*(exp (2*L)*M₆/τ^6))) := by
  intro a z
  let j₀:Fin p:=⟨0,NeZero.pos _⟩
  have mm:0≤M₆:=(integral_nonneg (μ:=(P:Measure (Vec p)))
      (fun y=>show 0≤y j₀ ^ 6 by positivity)).trans (data.2 j₀).2
  have h:=central_gaussian_tail_budget P A data.1 fac Kp ep central
  have h' := (mul_le_mul_of_nonneg_left (normal_tail_lower sn) (Nat.cast_nonneg p)).trans h
  have b:=normalTailConstant_pos
  apply (sum_le_sum (s:=univ) fun j _=>envelope_integral (n:=n) P j pos hp bn cn sn
    (data.2 j).1 (data.2 j).2 (data.1.1 j).2.2.1 (data.1.1 j).2.2.2 budget).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right h' (show 0≤2*(1+C)/normalTailConstant by positivity))
  apply le_of_eq
  field_simp
  <;> ring
end OrdinaryWildThreeHalves.Section811.Tail
