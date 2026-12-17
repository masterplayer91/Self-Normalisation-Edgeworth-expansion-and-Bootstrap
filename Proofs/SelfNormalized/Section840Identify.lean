import SelfNormalized.Section840Expand
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open EvenFit.Signed
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} {Y:Vec p→ℝ} {g:ℝ} {I:Fin k→Fin p}
set_option maxHeartbeats 6000000
open EvenFit.One.Trilinear (monomial)
open Response (score_cross)
theorem slot2_clean [NeZero n] [NeZero p] (law:dataClass P M κ K) (hy:HasScore (P:Measure (Vec p)) Y L)
    (s g:ℝ) (I:Fin k→Fin p) (i j:Fin k) :
    (n:ℝ)*cumulant2 n P I s (Strip.scaled n g Y) i j =
      (g*Response.crossScore P Y (I i) - s/2*Response.mom3 P (I i) (I j) (I j))/√n:=by
  have np:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  have dn:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p))
  have sf:=sq_sqrt np.le
  let μ:= (P:Measure (Vec p))
  have sqi:Integrable (fun x:Vec p=>x (I i)^2) μ:=by
    by_contra ibad
    have h:=(law.1 (I i)).2.1
    rw [integral_undef ibad] at h
    norm_num at h
  have xi:=((memLp_two_iff_integrable_sq (measurable_pi_apply (I i)).aestronglyMeasurable).mpr
    sqi).integrable one_le_two
  have hu:Integrable (fun x:Vec p=>x (I i)*Y x) μ:=(score_cross law hy (I i)).1
  have ht:Integrable (fun x:Vec p=>x (I i)*x (I j)*x (I j)) μ:=
    cubic_integrable law (monomial _ _ _)
  have e:secondSlot n I s (Strip.scaled n g Y) i j = fun x=>
       (s/2*x (I i)+g*(x (I i)*Y x)-s/2*(x (I i)*x (I j)*x (I j)))/(n*√n):=by
    funext x
    unfold secondSlot Strip.scaled
    rw [pow_succ (√n) 2,sf]
    field_simp
    ring
  have iadd: Integrable (fun v:Vec p=>s/2*v (I i)+g*(v (I i)*Y v)) (P:Measure (Vec p)):=
    (xi.const_mul _).add (hu.const_mul _)
  rw [cumulant2,e,integral_div,integral_sub iadd (ht.const_mul (s/2)),
      integral_add (xi.const_mul (s/2)) (hu.const_mul g)]
  simp only [μ,integral_const_mul,(law.1 (I i)).1, mul_zero,zero_add]
  unfold Response.crossScore Response.mom3
  field_simp <;> ring

theorem slot3_clean [NeZero n] (P:ProbabilityMeasure (Vec p)) (I:Fin k→Fin p) (i j l:Fin k) :
    (n:ℝ)*cumulant3 n P I i j l = ((1/6)*Response.mom3 P (I i) (I j) (I l))/√n:=by
  have np:(0:ℝ)<n:=by exact_mod_cast NeZero.pos n
  unfold cumulant3 thirdSlot Response.mom3
  rw [integral_div,pow_succ (√n) 2,sq_sqrt np.le]
  field_simp <;> ring

theorem avg2 (law:dataClass P M κ K) (hy:HasScore (P:Measure (Vec p)) Y L)
    (I:Fin k→Fin p) (D:Fin k→Fin k→ℝ) (s g:ℝ):
    (∫v,(∑i,∑j,(g*(v (I i)*Y v) - s/2*(v (I i)*v (I j)*v (I j)))*D i j) ∂(P:Measure (Vec p)))=
    ∑i,∑j,(g*Response.crossScore P Y (I i)-s/2*Response.mom3 P (I i) (I j) (I j))*D i j:=by
  have ti(i j):Integrable (fun v:Vec p=>v (I i)*v (I j)*v (I j)) (P:Measure (Vec p)):=
    cubic_integrable law (monomial _ _ _)
  have h(i j):Integrable (fun v:Vec p=>(g*(v (I i)*Y v) - s/2*(v (I i)*v (I j)*v (I j)))*D i j) (P:Measure (Vec p)):=((((score_cross law hy (I i)).1.const_mul g).sub
    ((ti i j).const_mul (s/2))).mul_const (D i j))
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>h i j))]
  apply sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun j _=>h i j)]
  apply sum_congr rfl;intro j _
  rw [integral_mul_const,integral_sub ((score_cross law hy (I i)).1.const_mul _)
    ((ti i j).const_mul _),integral_const_mul,integral_const_mul]
  rfl

theorem avg3 (law:dataClass P M κ K) (I:Fin k→Fin p) (D:Fin k→Fin k→Fin k→ℝ):
    (∫v,(∑i,∑j,∑l,D i j l*(v (I i)*v (I j)*v (I l))) ∂(P:Measure (Vec p)))=
    ∑i,∑j,∑l,D i j l*Response.mom3 P (I i) (I j) (I l):=by
  have t(i j l):Integrable (fun v:Vec p=>D i j l*(v (I i)*v (I j)*v (I l))) (P:Measure (Vec p)):=
    (cubic_integrable law (monomial _ _ _)).const_mul _
  have u(i j):=integrable_finset_sum univ (fun l _=>t i j l)
  have r(i):=integrable_finset_sum univ (fun j _=>u i j)
  rw [integral_finset_sum _ (fun i _=>r i)]
  apply sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun j _=>u i j)]
  apply sum_congr rfl;intro j _
  rw [integral_finset_sum _ (fun l _=>t i j l)]
  apply sum_congr rfl;intro l _
  rw [integral_const_mul]
  rfl

theorem avgLeg (law:dataClass P M κ K) (hy:HasScore (P:Measure (Vec p)) Y L)
    (I:Fin k→Fin p) (V:Fin k→Vec p) (E:Set (Vec p)) (g:ℝ):
    (∫v,g*leg V E (fun i=>v (I i))*Y v ∂(P:Measure (Vec p)))=
      leg V E (fun i=>g*Response.crossScore P Y (I i)):=by
  have e (v:Vec p): g*leg V E (fun i=>v (I i))*Y v =
      ∑i,∑j,(g*(v (I i)*Y v) - (0:ℝ)/2*(v (I i)*v (I j)*v (I j)))*
         (∫w in E,fitQuadratic (V i) (V j) w ∂fitStd p):=by
    simp only [leg,mul_sum,sum_mul]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  simp_rw [e]
  rw [avg2 law hy]
  simp only [zero_div,zero_mul,sub_zero,leg]

theorem row_expanded (V:Fin k→Vec p) (I:Fin k→Fin p) (s g:ℝ) (Y:Vec p→ℝ) (v w:Vec p):
    rowDensity V I s g Y v w =
    (∑i,∑j,∑l, (1/6*fitCubic (V i) (V j) (V l) w)*(v (I i)*v (I j)*v (I l))) +
    ∑i,∑j,(g*(v (I i)*Y v)-s/2*(v (I i)*v (I j)*v (I j)))*fitQuadratic (V i) (V j) w:=by
  simp only [rowDensity,rowSkew,fit_project3,fit_project2,squareDir,mul_sum]
  rw [add_assoc]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro l _
    ring
  · rw [←sum_add_distrib]
    apply sum_congr rfl;intro i _
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro j _
    ring

theorem means [NeZero n] [NeZero p] (law:dataClass P M κ K)
    (hy:HasScore (P:Measure (Vec p)) Y L)
    (V:Fin k→Vec p) (I:Fin k→Fin p) (s g:ℝ) :
    scoreDensity n P I V s (Strip.scaled n g Y) = predictionDensity n P V I s g Y:=by
  funext w
  let α := fun i j l=>1/6*fitCubic (V i) (V j) (V l) w
  let β := fun i j=>fitQuadratic (V i) (V j) w
  have i₁(i j l):Integrable (fun v:Vec p=>α i j l * (v (I i)*v (I j)*v (I l))) (P:Measure (Vec p)):=
    (cubic_integrable law (monomial _ _ _)).const_mul _
  have i₂(i j):Integrable (fun v:Vec p=>(g*(v (I i)*Y v)-s/2*(v (I i)*v (I j)*v (I j)))*β i j)
      (P:Measure (Vec p)):=
    ((((score_cross law hy (I i)).1.const_mul g).sub
      ((cubic_integrable law (monomial _ _ _)).const_mul (s/2))).mul_const _)
  unfold predictionDensity scoreDensity
  simp_rw [row_expanded]
  rw [integral_add (integrable_finset_sum _ (fun i _=>integrable_finset_sum _
      (fun j _=>integrable_finset_sum _ (fun l _=>i₁ i j l))))
      (integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>i₂ i j))),
      avg3 law I α,avg2 law hy I β,mul_add,add_div]
  simp only [mul_sum,sum_div]
  refine congrArg (fun x:ℝ=>1+x) (congrArg₂ (· + ·) ?_ ?_)
  · apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro l _
    rw [←mul_assoc,slot3_clean]
    unfold α
    ring
  · apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [←mul_assoc,slot2_clean law hy]
    unfold β
    ring

end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
