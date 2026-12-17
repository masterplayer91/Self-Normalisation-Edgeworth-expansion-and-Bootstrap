import SelfNormalized.Section821OneGap
import SelfNormalized.Section821Criterion
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η M₆:ℝ}

open DoubleWild
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube (reference_level)
open SelfNormalized.Specification (matching)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

theorem positive_center (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃r:ℝ,0<r ∧ ∀(p:ℕ)[NeZero p](P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) → r/rootDim p≤s:=by
  let W:=|2*localGaussianSlope U (η/2)|+1
  have wp:0<W:=by unfold W;positivity
  let r:=min 1 (η/2/W)
  have rp:0<r:=by unfold r;positivity
  refine ⟨r,rp,?_⟩
  intro p _ P F data fac s tc
  have pn:=root_pos p
  have nn:0≤r/rootDim p:=by positivity
  have e:r/rootDim p*√(logSize 1 p)=r:=by rw [←Moving.dim_eq,div_mul_cancel₀ _ pn.ne']
  have z:=Move.absolute_slope (n:=1) P F data fac up ep (by linarith) tc nn
    (e.le.trans (min_le_left ..)) (t:=s-r/rootDim p) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg nn])
  rw [e] at z
  have b:=z.trans ((mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) rp.le).trans
    (show W*r≤η/2 from (le_div_iff₀' wp).mp (min_le_right ..)))
  have ct:curve F (s-r/rootDim p)∈Icc (η/2) (1-η/2):=by
    constructor <;> linarith only [tc.1,tc.2,(abs_le.mp b).1,(abs_le.mp b).2]
  exact sub_nonneg.mp (radius_nonneg F (half_pos ep) ct)


/-- The Gaussian factor and a valid comparison window are constructed
for every admissible row law. Its lower endpoint is the absolute cube
radius at level η. The double procedure still uses the one-sided score. -/
theorem double_envelope (wt:matching ν B) (kp:0<κ) (ku:κ≤U)
    (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆):
    ∃C L:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass6 P M κ U M₆ →
    ∃A:Matrix (Fin p) (Fin p) ℝ,
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) ∧
    let s:=factorRadius A η
    0<s ∧ s≤topRadius n p L ∧ curve A s=η ∧
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (acceptLow P A ν s L η V W a) ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤ (sample P n).real (acceptHigh P A ν s L η V W a):=by
  have up:=kp.trans_le ku
  obtain ⟨c,cp,gap⟩:=gap_of_density wt.1
  have w:weightClass ν B:=⟨wt.2.2.1,wt.2.2.2.1,wt.2.1⟩
  let L:=gaussianSaddleCap (η/2)
  have ln:0≤L:=sqrt_nonneg _
  obtain ⟨C,cc,h⟩:=adaptive_coverage w wt.2.2.2.2 kp up cp gap ep eu mn an L
  obtain ⟨r,rp,low⟩:=positive_center (M:=M) (κ:=κ) up ep eu
  refine ⟨C,L,cc,?_⟩
  intro n p _ _ P data
  obtain ⟨std,spec⟩:=gaussian_class_from_data P data.1
  obtain ⟨A,fac⟩:=SelfNormalized.Manuscript.exists_gaussian_factor P kp.le spec
  let s:=factorRadius A η
  have he:η∈Icc η (1-η):=⟨le_rfl,by linarith⟩
  have hit:curve A s=η:=reference_level P A std fac ep he
  have tc:curve A s∈Icc η (1-η):=by rw [hit];exact he
  have sp:0<s:=(div_pos rp (root_pos p)).trans_le (low p P A data.1 fac s tc)
  have b:|s|≤L*√(logSize 1 p):=gaussian_central_absolute P A data.1 fac
    (half_pos ep) (by linarith) (Move.central_abs A ep tc)
  have d:logSize 1 p≤logSize n p:=by
    simp only [logSize,Nat.cast_one,log_one]
    linarith only [Real.log_natCast_nonneg n]
  have sb:s≤topRadius n p L:=(le_abs_self s).trans (b.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt d) ln))
  exact ⟨A,fac,sp,sb,hit,h n p P A data fac s sp sb tc⟩

end OrdinaryWildThreeHalves.EvenFit.One
