import SelfNormalized.Section819OneRelative
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem product_core {ι:Type*} (S:Finset ι) (u g s:ι→ℂ) (m e o:ι→ℝ)
    (pu:∀i,‖u i‖≤m i) (pg:∀i,‖g i‖≤m i)
    (he:∀i,‖u i-g i*(1+s i)‖≤m i*e i)
    (ho:∀i,‖u i-g i‖≤m i*(2*o i)) (hs:∀i,‖s i‖≤o i) :
    ‖(∏ i ∈ S,u i) - (∏ i ∈ S,g i)*(1+∑ i ∈ S,s i)‖≤
       (∏ i ∈ S,m i)*((∑ i ∈ S,e i)+(∑ i ∈ S,o i)^2) := by
  classical
  have mn (i):0≤m i:=(norm_nonneg _).trans (pu i)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T h ih =>
    let U:=∏ j ∈ T,u j
    let A:=∏ j ∈ T,g j
    let M:=∏ j ∈ T,m j
    let H:=∑ j ∈ T,s j
    let E:=∑ j ∈ T,e j
    let O:=∑ j ∈ T,o j
    have M0:0≤M:=prod_nonneg fun j _=>mn j
    have hb:‖H‖≤O:=(norm_sum_le ..).trans (sum_le_sum fun j _=>hs j)
    have ha:‖A‖≤M:=by
      unfold A;rw [norm_prod]; exact prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>pg j)
    have j2:‖U-A*(1+H)‖≤M*(E+O^2):=ih
    simp only [prod_insert h,sum_insert h]
    change ‖u i*U - g i*A*(1+(s i+H))‖ ≤ m i*M*(e i+E+(o i+O)^2)
    rw [show u i*U - g i*A*(1+(s i+H)) =
      (u i-g i*(1+s i))*A+u i*(U-A*(1+H))+
      (u i-g i)*(A*H) by ring]
    refine (norm_add_le ..).trans ((add_le_add_right (norm_add_le ..) _).trans ?_)
    simp only [norm_mul]
    have en:0≤m i*e i:=(norm_nonneg _).trans (he i)
    have on:0≤m i*(2*o i):=(norm_nonneg _).trans (ho i)
    refine (add_le_add (add_le_add (mul_le_mul (he i) ha (norm_nonneg _) en)
      (mul_le_mul (pu i) j2 (norm_nonneg _) (mn i)))
      (mul_le_mul (ho i) (mul_le_mul ha hb (norm_nonneg _) M0)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) on)).trans ?_
    linarith only [mul_nonneg (mul_nonneg (mn i) M0) (sq_nonneg (o i))]

theorem product {ι:Type*} [Fintype ι]
    (wgt:weightClass ν B) (bn:0≤B) (match3:Matches ν) (z d:ι→ℂ) (m:ι→ℝ)
    (hp:∀i,‖tangentWildFactor ν (z i) (d i)‖≤m i)
    (hg:∀i,‖G (z i) (d i)‖≤m i) :
    let r:=fun i=>(B+1)*radius (z i) (d i)
    let F:=(K+K^2*(∑ i,r i^2))*(∑ i,r i^4)
    ‖(∏ i,tangentWildFactor ν (z i) (d i)) -
      Complex.exp (∑ i,core (z i) (d i)) * (1+∑i,skew (z i) (d i))‖ ≤ (∏ i,m i)*F ∧
    ‖∑i,skew (z i) (d i)‖^2 ≤ F := by
  intro r F
  have mn (i):0≤m i:=(norm_nonneg _).trans (hp i)
  have rn (i):0≤r i:=mul_nonneg (by positivity) (rnon _ _)
  have a i:=relative wgt bn match3 (z i) (d i) (hp i) (hg i)
  have h:=product_core univ _ _ _ m (fun i=>K*r i^4) (fun i=>K*r i^3) hp hg
    (fun i=>(a i).1) (fun i=>(a i).2.1) (fun i=>(a i).2.2)
  have bound: (∑i,K*r i^4)+(∑i,K*r i^3)^2 ≤ F:=by
    rw [←mul_sum,←mul_sum,mul_pow]
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (square_cube r) (sq_nonneg K)]
  rw [Complex.exp_sum]
  constructor
  · exact h.trans (mul_le_mul_of_nonneg_left bound (prod_nonneg fun i _=>mn i))
  · have hs:‖∑i,skew (z i) (d i)‖≤∑i,K*r i^3:=
      (norm_sum_le ..).trans (sum_le_sum fun i _=>(a i).2.2)
    exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
      ((le_add_of_nonneg_left (sum_nonneg fun i _=>mul_nonneg Kn (by positivity))).trans bound)

end OrdinaryWildThreeHalves.EvenFit.One
