import SelfNormalized.Section820NormLocal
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


def normEntry (J:Finset (Fin p)) (r:ℝ) (i j:Fin p):=if i∈J then if j∈J then r else 0 else 0
def normTable (G:Finset (Fin p)→ℝ):Table p:=fun i j=>∑J,normEntry J (G J) i j

theorem normTable_mass {G:Finset (Fin p)→ℝ} (gp:∀J,0≤G J):
    priceMass (normTable G)=∑J,(J.card:ℝ)^2*G J:=by
  have nn(J:Finset (Fin p))(i j):0≤normEntry J (G J) i j:=by
    unfold normEntry;split_ifs <;> first|exact gp J|exact le_rfl
  have v(i j:Fin p):0≤normTable G i j:=sum_nonneg fun J _=>nn J i j
  have e(J:Finset (Fin p)):(∑i,∑j,normEntry J (G J) i j)=(J.card:ℝ)^2*G J:=by
    have a(i:Fin p):(∑j,normEntry J (G J) i j)=if i∈J then J.card*G J else 0:=by
      by_cases u:i∈J
      · simp only [normEntry,if_pos u,←sum_filter,filter_mem_eq_inter,Finset.univ_inter,sum_const,nsmul_eq_mul]
      · simp [normEntry,u]
    simp only [a,←sum_filter,filter_mem_eq_inter,Finset.univ_inter,sum_const,nsmul_eq_mul,pow_two,mul_assoc]
  simp only [priceMass,abs_of_nonneg (v _ _)]
  unfold normTable
  rw [show (∑i,∑j,∑J,normEntry J (G J) i j)=∑i,∑J,∑j,normEntry J (G J) i j by
    exact sum_congr rfl fun _ _=>sum_comm,sum_comm]
  exact sum_congr rfl fun J _=>e J

theorem normTable_price [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) {a d s:ℝ} (central:curve A s∈Icc η (1-η))
    (near:∀t:ℝ,|curve A t-a|≤d→curve A t∈Icc (η/2) (1-η/2) ∧
      0<t ∧ |min s t-s| * (1+|s|) ≤ 1):
    ∃H:Table p, controlsPrice n P A a d H ∧ priceMass H ≤
      (maskFactor κ U (windowCap κ η)*sumBudget U η (maskZ κ U))*logSize 1 p:=by
  let C:=maskFactor κ U (windowCap κ η)
  let F:=C*logSize 1 p
  let G:=fun J:Finset (Fin p)=>F*(weight A s (maskZ κ U) J *J.card)
  have cp:0≤C:=mask_factor_nn kp U _
  have fp:0≤F:=mul_nonneg cp (zero_le_one.trans (logSize_ge_one ..))
  have wn(J):0≤weight A s (maskZ κ U) J:=weight_nn (maskZ_nn κ U) A s J
  have gn(J):0≤G J:=mul_nonneg fp (mul_nonneg (wn J) (Nat.cast_nonneg _))
  refine ⟨normTable G,?_,?_⟩
  · intro t ht i j
    obtain ⟨tc,_,st⟩:=near t ht
    have tu:=(window_bound (n:=1) data fac kp ep eu tc).2.1
    have b(u v):|matrixUnit i j u v|≤1:=by unfold matrixUnit;split_ifs <;>simp
    have localPrice (J:Finset (Fin p)):
        |layerSlope P A univ t J (matrixUnit i j)|≤normEntry J (G J) i j:=by
      by_cases r:i∈J ∧ j∈J
      · rw [normEntry,if_pos r.1,if_pos r.2]
        exact layer_near_price data kp up A fac _ b tu st J
      · rw [layer_away P A t J i j r,abs_zero]
        unfold normEntry;split_ifs <;> first|exact gn J|exact le_rfl
    have z(J:Finset (Fin p)):layerSlope P A ∅ t J=0:=by
      by_cases h:J=∅ <;>simp [layerSlope,h]
    have y:responseSlope P A ∅ t (truncOrder (rate n p))=0:=by simp [responseSlope,z]
    have q:=mask_response P A ∅ t (truncOrder (rate n p)) (matrixUnit i j)
    simp only [y,z,LinearMap.zero_apply,zero_sub,abs_neg] at q
    exact (q.trans (sum_le_sum fun J _=>localPrice J)).trans (le_abs_self _)
  · rw [normTable_mass gn]
    have id:(C*sumBudget U η (maskZ κ U))*logSize 1 p= F*sumBudget U η (maskZ κ U):=by
      unfold F;ring
    rw [id]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (weight_bound data fac up ep (maskZ_nn κ U) central) fp)
    rw [mul_sum]
    refine sum_le_sum ?_
    intro J _
    have pow:(J.card:ℝ)^3≤(1+J.card:ℝ)^9:=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (by simp) (by decide))
    calc
      _ = F*(weight A s (maskZ κ U) J*(J.card:ℝ)^3):=by unfold G;ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow (wn J)) fp

/-- A common coefficientwise envelope on a neighborhood of each central
Gaussian quantile. Its total mass has a single logarithm of the dimension,
uniformly in the sample size and all standardized row laws in the class. -/
theorem price_envelope (kp:0<κ) (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃C d:ℝ,0<C ∧ 0<d ∧ ∀(n p:ℕ)[NeZero n][NeZero p]
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),∃H:Table p,controlsPrice n P A a d H ∧ priceMass H ≤ C*logSize 1 p:=by
  let C:=maskFactor κ U (windowCap κ η)*sumBudget U η (maskZ κ U)
  have cn:0≤C:=mul_nonneg (mask_factor_nn kp U _) (exp_pos _).le
  obtain ⟨d,dp,_,loc⟩:=local_interval up ep eu
  refine ⟨C+1,d,by positivity,dp,?_⟩
  intro n p _ _ P A data fac a ha
  have id:curve A (factorRadius A a)=a:=reference_level P A (gaussian_class_from_data P data).1 fac ep ha
  have cent:curve A (factorRadius A a)∈Icc η (1-η):=id.symm ▸ ha
  obtain ⟨H,ctl,bd⟩:=normTable_price (n:=n) (a:=a) (d:=d) data kp up A fac ep eu cent
    (fun t ht=>loc p P A data fac _ cent t (by rw [id];exact ht))
  exact ⟨H,ctl,bd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (logSize_ge_one ..)))⟩

end OrdinaryWildThreeHalves.EvenFit
