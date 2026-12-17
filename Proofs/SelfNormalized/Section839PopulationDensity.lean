import SelfNormalized.Section839Fubini
import SelfNormalized.Section839Shift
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

open EvenFit.One.Trilinear (Cubic monomial coeff row cubic_integral)
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} {Y:Vec p→ℝ} {g:ℝ}
variable {I:Fin k → Fin p}
set_option maxHeartbeats 5000000

open Response (shellEvent)

def predictionDensity (n:ℕ) (P:ProbabilityMeasure (Vec p)) (V:Fin k→Vec p)
    (I:Fin k→Fin p) (s g:ℝ) (Y:Vec p→ℝ) (w:Vec p):=
  1+(∫v,rowDensity V I s g Y v w ∂(P:Measure (Vec p)))/√n

theorem row_integral (I:Fin k→Fin p) (s g:ℝ) (Y:Vec p→ℝ)
    (v:Vec p) (V:Fin k→Vec p) (E:Set (Vec p)):
    (∫w in E,rowDensity V I s g Y v w ∂fitStd p)=
    (∑i,∑j,∑l,tensor V s E i j l*(v (I i)*v (I j)*v (I l)))+
    (g*leg V E (fun i=>v (I i)))*Y v:=by
  have hi(i j):IntegrableOn (fun w=>g*(v (I i)*Y v)*fitQuadratic (V i) (V j) w) E
      (fitStd p):=(((fit_quadratic_mem ..).integrable (by norm_num)).const_mul _).integrableOn
  have hu(i):IntegrableOn (fun w=>∑j,g*(v (I i)*Y v)*fitQuadratic (V i) (V j) w)
      E (fitStd p):=integrable_finset_sum _ (fun j _=>hi _ _)
  unfold rowDensity
  rw [integral_add (((row_skew_mem ..).integrable (by norm_num)).integrableOn)
    (integrable_finset_sum _ (fun i _=>hu i)),integral_finset_sum _ (fun i _=>hu i)]
  refine congrArg₂ (· + ·) (cubic_integral V s E (fun i=>v (I i))) ?_
  simp only [leg,sum_mul,mul_sum]
  apply sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun j _=>hi i j)]
  apply sum_congr rfl;intro j _
  rw [integral_const_mul];ring

theorem prediction_mass [NeZero p] (h:Central P F M κ K η q s)
    (hy:HasScore (P:Measure (Vec p)) Y L) (jn:J.Nonempty) (n:ℕ) (g:ℝ):
    let A:=mat F J
    let V:=dual P F J
    (∫w in shellEvent A s,predictionDensity n P V (ordered J) s g Y w ∂fitStd p)=
    upperIntersection F J s + movedCorrection n P F s g Y J:=by
  intro A V
  let E:=shellEvent A s
  have eq:(fitStd p).real E=upperIntersection F J s:=base_mass h.law h.kp h.up h.fac J s
  have r:=row_joint h.law hy V (ordered J) s g
  have i: IntegrableOn (fun w=>(∫v,rowDensity V (ordered J) s g Y v w ∂(P:Measure (Vec p)))/√n)
      E (fitStd p):=(r.real E).integral_prod_right.div_const _
  unfold predictionDensity
  rw [integral_add (integrable_const _) i,setIntegral_const,smul_eq_mul,mul_one,
    integral_div,r.rectangle E,eq,movedCorrection]
  simp only [row_integral,movedTerm,rowTerm,if_neg jn.ne_empty,linLayer]
  rfl

def rowSymbol (a:Fin k→ℂ) (I:Fin k→Fin p) (s g:ℝ) (Y:Vec p→ℝ) (v:Vec p):=
  skew (linearWave a (fun i=>v (I i))) (quadraticWave a s (fun i=>v (I i)))+
    ∑i,∑j,((g*(v (I i)*Y v):ℝ):ℂ)*(a i*a j)

theorem row_rep (V:Fin k→Vec p) (I:Fin k→Fin p) (s g:ℝ) (Y:Vec p→ℝ) (v:Vec p):
    FitRep (rowDensity V I s g Y v) (fun z=>rowSymbol (fun j=>fitEval (V j) z) I s g Y v):=
  (row_skew V s _).add (FitRep.sum (fun i=>FitRep.sum (fun j=>
    (fit_quadratic (V i) (V j)).smul (g*(v (I i)*Y v)))))
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
