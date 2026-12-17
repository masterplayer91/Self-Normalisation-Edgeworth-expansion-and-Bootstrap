import SelfNormalized.Section839IntPopRestore
import SelfNormalized.Section839Integrable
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

structure Joint (P:ProbabilityMeasure (Vec p)) (φ:Vec p→Vec p→ℝ):Prop where
  real (E:Set (Vec p)): Integrable (fun t:Vec p×Vec p=>φ t.1 t.2)
    ((P:Measure (Vec p)).prod ((fitStd p).restrict E))
  tilt (z:Fin p→ℂ): Integrable (fun t:Vec p×Vec p=>(φ t.1 t.2:ℂ)*fitPhase z t.2)
    ((P:Measure (Vec p)).prod (fitStd p))

namespace Joint
variable {φ ψ:Vec p→Vec p→ℝ}
theorem pureTerm {h f:Vec p→ℝ} {A:(Fin p→ℂ)→ℂ} (hi:Integrable h (P:Measure (Vec p))) (ff:FitRep f A):
    Joint P (fun v w=>h v*f w):=by
  refine ⟨fun _=>hi.mul_prod ff.base.integrableOn,fun z=>?_⟩
  simp only [Complex.ofReal_mul,mul_assoc]
  exact hi.ofReal.mul_prod (ff.intg z)

theorem add (h:Joint P φ) (u:Joint P ψ):Joint P (fun v w=>φ v w+ψ v w):=by
  refine ⟨fun E=>(h.real E).add (u.real E),fun z=>?_⟩
  simp only [Complex.ofReal_add,add_mul]
  exact (h.tilt z).add (u.tilt z)

theorem total {f:Fin k→Vec p→Vec p→ℝ} (hh:∀i,Joint P (f i)):
    Joint P (fun v w=>∑i,f i v w):=by
  refine ⟨fun E=>integrable_finset_sum _ (fun i _=>(hh i).real E),fun z=>?_⟩
  simp only [Complex.ofReal_sum,sum_mul]
  exact integrable_finset_sum _ (fun i _=>(hh i).tilt z)

theorem scaled (h:Joint P φ) (u:ℝ):Joint P (fun v w=>u*φ v w):=by
  refine ⟨fun E=>(h.real E).const_mul _,fun z=>?_⟩
  simp only [Complex.ofReal_mul,mul_assoc]
  exact (h.tilt z).const_mul _

theorem rectangle (h:Joint P φ) (E:Set (Vec p)):
    (∫w in E,(∫v,φ v w ∂(P:Measure (Vec p))) ∂fitStd p)=
    (∫v,(∫w in E,φ v w ∂fitStd p) ∂(P:Measure (Vec p))):=
  (integral_integral_swap (f:=φ) (h.real E)).symm

theorem transform (h:Joint P φ) (z:Fin p→ℂ):
    (∫w,((∫v,φ v w ∂(P:Measure (Vec p))):ℂ)*fitPhase z w ∂fitStd p)=
    (∫v,(∫w,(φ v w:ℂ)*fitPhase z w ∂fitStd p) ∂(P:Measure (Vec p))):=by
  rw [integral_integral_swap (f:=fun v w=>(φ v w:ℂ)*fitPhase z w) (h.tilt z)]
  simp_rw [integral_mul_const]
end Joint

def rowDensity (V:Fin k→Vec p) (I:Fin k→Fin p) (s g:ℝ)
    (Y:Vec p→ℝ) (v w:Vec p):=
  rowSkew V s (fun i=>v (I i)) w +
    ∑i,∑j,(g*(v (I i)*Y v))*fitQuadratic (V i) (V j) w

theorem row_joint (law:dataClass P M κ K) (hy:HasScore (P:Measure (Vec p)) Y L)
    (V:Fin k→Vec p) (I:Fin k→Fin p) (s g:ℝ):
    Joint P (rowDensity V I s g Y):=by
  unfold rowDensity
  apply Joint.add
  · let A:=fun w u=>rowSkew V s u w
    let S:=fun i j l w=>coeff (A w) i j l
    have rep(i j l:Fin k):∃F,FitRep (S i j l) F:=by
      let r:=fun (u:Vec k)=>row_skew V s u
      let e:=EvenFit.One.Trilinear.unit (k:=k)
      have h:=(((r (e i+e j+e l)).add ((r (e i+e j-e l)).smul (-1))).add
        ((r (e i-e j+e l)).smul (-1))).add ((r (-e i+e j+e l)).smul (-1))
      have hh:=h.smul (1/24)
      have x:S i j l=fun w=>(1/24)*(A w (e i+e j+e l)+(-1)*A w (e i+e j-e l)+
          (-1)*A w (e i-e j+e l)+(-1)*A w (-e i+e j+e l)):=by
        funext w;unfold S EvenFit.One.Trilinear.coeff e;ring
      rw [x];exact ⟨_,hh⟩
    have eq:(fun v:Vec p=>fun w=>rowSkew V s (fun i=>v (I i)) w)=
        fun v w=>∑i,∑j,∑l,(v (I i)*v (I j)*v (I l))*S i j l w:=by
      funext v w
      refine (EvenFit.One.Trilinear.row V s w (fun i=>v (I i))).trans ?_
      exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun l _=>mul_comm _ _
    rw [eq]
    apply Joint.total;intro i
    apply Joint.total;intro j
    apply Joint.total;intro l
    exact Joint.pureTerm (cubic_integrable law (monomial _ _ _)) (rep i j l).choose_spec
  · apply Joint.total;intro i
    apply Joint.total;intro j
    exact Joint.pureTerm ((Response.score_cross law hy (I i)).1.const_mul g) (fit_quadratic _ _)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
