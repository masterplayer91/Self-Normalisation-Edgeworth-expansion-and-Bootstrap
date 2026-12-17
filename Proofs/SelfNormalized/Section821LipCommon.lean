import SelfNormalized.Section821LipLayer
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

theorem lip_price [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B) (ht:|t|≤B) (rs:r≤s) (st:s≤t) (i j:Fin p):
    |priceTable n P A univ t i j - priceTable n P A univ s i j| ≤
      normTable (lipWeight A r κ U B) i j * (t-s):=by
  have b(u v):|matrixUnit i j u v|≤1:=by unfold matrixUnit;split_ifs <;>simp
  unfold normTable
  rw [sum_mul]
  apply (response_lipschitz P A s t _ (matrixUnit i j)).trans
  apply sum_le_sum;intro J _
  by_cases q:i∈J ∧ j∈J
  · rw [normEntry,if_pos q.1,if_pos q.2]
    exact layer_lipschitz data kp up A fac _ b hb hr hs ht rs st J
  rw [layer_away P A t J i j q,layer_away P A s J i j q,sub_self,abs_zero]
  apply mul_nonneg _ (sub_nonneg.mpr st)
  unfold normEntry
  split_ifs <;>first|exact lip_weight_nn _ _ kp _ (by linarith) _|exact le_rfl

theorem lip_mass [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (central:curve A r∈Icc η (1-η)) (bn:0≤B):
    priceMass (normTable (lipWeight A r κ U B)) ≤
      sumBudget U η (exp (fitShift κ U)) * (lipFactor κ U * B^3):=by
  have vn:=lip_factor_pos kp U
  rw [normTable_mass (lip_weight_nn A r kp U bn)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (weight_bound data fac up ep (exp_pos (fitShift κ U)).le central) (by positivity))
  rw [sum_mul]
  apply sum_le_sum;intro J _
  have pow:(1+J.card:ℝ)^2*(J.card:ℝ)^4≤(1+J.card:ℝ)^9:=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) 4)
      (sq_nonneg _)).trans (by rw [←pow_add];exact pow_le_pow_right₀ (by simp) (by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pow (weight_nn (exp_pos _).le _ _ _)) (by positivity))
  unfold lipWeight;exact le_of_eq (by ring)

/-- A common Lipschitz envelope for all central radii, with no dependence
on the truncation order or the sample size. -/
theorem common_price_lipschitz (kp:0<κ) (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀(p:ℕ)[NeZero p]
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∃H:Table p,priceMass H ≤ C*(√(logSize 1 p))^3 ∧
      ∀ (n:ℕ) (s t:ℝ),curve A s∈Icc η (1-η) → curve A t∈Icc η (1-η) →
      ∀ i j, |priceTable n P A univ t i j - priceTable n P A univ s i j| ≤ H i j * |t-s|:=by
  let b:=η/2
  have bp:0<b:=by unfold b;positivity
  have bu:b<1/2:=by unfold b;linarith
  let V:=windowCap κ b
  let C:=sumBudget U b (exp (fitShift κ U)) * (lipFactor κ U * (V+2)^3)
  have vp:0<V:=zero_lt_one.trans_le (windowCap_one ..)
  have cp:0<C:=mul_pos (exp_pos _) (mul_pos (lip_factor_pos kp U) (by positivity))
  refine ⟨C,cp,?_⟩
  intro p _ P A data fac
  let r:=factorRadius A b
  let B:=(V+2)*√(logSize 1 p)
  have h1:1≤√(logSize 1 p):=one_le_sqrt.mpr (logSize_ge_one 1 p)
  have hb:2≤B:=by unfold B;nlinarith only [vp,h1]
  have hit:curve A r=b:=reference_level P A (gaussian_class_from_data P data).1 fac bp
    ⟨le_rfl,by linarith⟩
  have cent:curve A r∈Icc b (1-b):=by rw [hit];exact ⟨le_rfl,by linarith⟩
  have width(t:ℝ) (tc:curve A t∈Icc b (1-b)):|t|+2≤B:=by
    have ht:= (window_bound (n:=1) data fac kp bp bu (t:=t)
      ⟨by linarith only [tc.1,bp],by linarith only [tc.2,bp]⟩).2.1
    unfold B V;linarith only [h1,ht]
  have hr:1+|r|≤B:=by linarith only [width r cent]
  have central(t:ℝ) (tc:curve A t∈Icc η (1-η)):r≤t ∧ |t|+2≤B:=by
    have lt:b<curve A t:=by unfold b;linarith only [tc.1,ep]
    exact ⟨le_of_not_gt fun bad=>not_le.mpr lt ((curve_mono A bad.le).trans_eq hit),
      width t ⟨lt.le,by unfold b;linarith only [tc.2,ep]⟩⟩
  refine ⟨normTable (lipWeight A r κ U B),
    (lip_mass data kp up A fac bp cent (by linarith:0≤B)).trans_eq ?_,?_⟩
  · unfold B C;ring
  intro n s t sc tc i j
  obtain ⟨rs,hs⟩:=central s sc
  obtain ⟨rt,ht⟩:=central t tc
  rcases le_total s t with st|ts
  · rw [abs_of_nonneg (sub_nonneg.mpr st)]
    exact lip_price data kp up A fac hb hr hs (by linarith) rs st i j
  · rw [abs_sub_comm,abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr ts)]
    exact lip_price data kp up A fac hb hr ht (by linarith) rt ts i j

end OrdinaryWildThreeHalves.EvenFit
