import PopulationCompact
import PerturbedReservoir
import LinearizedFaceCovariance
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalOrdinary OrdinaryCLT
variable {p:ℕ}
def toEucl (x:V p):EV p:=(EuclideanSpace.equiv (Fin p) ℝ).symm x
def diag (d:V p)(x:EV p):EV p:=toEucl (fun j=>d j*x j)
theorem toEucl_m:Measurable (toEucl (p:=p)):=(EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.measurable
theorem diag_m(d:V p):Measurable (diag d):=by apply toEucl_m.comp;fun_prop
theorem diagonal_inner(d:V p)(x u:EV p):⟪diag d x,u⟫=⟪x,diag d u⟫:=by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  apply sum_congr rfl;intro i _;change u i*(d i*x i)=(d i*u i)*x i;ring
theorem coord_equivNorm(d:V p){l r:ℝ}(lp:0≤l)(lo:∀i,l≤|d i|)(hi:∀i,|d i|≤r)(x:EV p):
    l*‖x‖≤‖diag d x‖ ∧ ‖diag d x‖≤r*‖x‖:=by
  by_cases emp:IsEmpty (Fin p)
  · letI:IsEmpty (Fin p):=emp
    have eq:∀y:EV p,y=0:=fun _=>Subsingleton.elim _ _
    rw [eq (diag d x),eq x];simp
  · haveI:Nonempty (Fin p):=not_isEmpty_iff.mp emp
    have r0:0≤r:=(abs_nonneg _).trans (hi (Classical.arbitrary (Fin p)))
    have nn(y:EV p):‖y‖^2=∑i,(y i)^2:=by
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)];simp only [Real.norm_eq_abs,sq_abs]
    have sq:‖diag d x‖^2=∑i,(d i)^2*(x i)^2:=by rw [nn];apply sum_congr rfl;intro i _;change (d i*x i)^2=_;ring
    have left: (l*‖x‖)^2≤‖diag d x‖^2:=by
      rw [sq,mul_pow,nn,mul_sum];apply sum_le_sum;intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ lp (lo i) 2
    have right: ‖diag d x‖^2≤(r*‖x‖)^2:=by
      rw [sq,mul_pow,nn,mul_sum];apply sum_le_sum;intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
    exact ⟨le_of_sq_le_sq left (norm_nonneg _),le_of_sq_le_sq right (mul_nonneg r0 (norm_nonneg _))⟩

def coreProperty (ν:Measure (EV p))(B k:ℝ):Prop:=
    (∀ᵐ x ∂ν,‖x‖≤B) ∧ (∀u:EV p,∫x,⟪x,u⟫ ∂ν=0) ∧
    (∀u:EV p,k*‖u‖^2≤∫x,⟪x,u⟫^2 ∂ν)

theorem core_scaled (ν:Measure (EV p))[IsProbabilityMeasure ν](d:V p){B κ l r:ℝ}
    (h:coreProperty ν B κ)(kp:0≤κ)(lp:0≤l)(rp:0≤r)(lo:∀i,l≤|d i|)(hi:∀i,|d i|≤r):
    coreProperty (ν.map (diag d)) (r*B) (κ*l^2):=by
  refine ⟨(ae_map_iff (diag_m d).aemeasurable (measurableSet_le measurable_id.norm measurable_const)).2
    (h.1.mono (fun x hx=>(coord_equivNorm d lp lo hi x).2.trans (mul_le_mul_of_nonneg_left hx rp))),?_,?_⟩
  · intro u
    rw [integral_map (diag_m d).aemeasurable (show Continuous (fun y:EV p=>⟪y,u⟫) by fun_prop).measurable.aestronglyMeasurable]
    simp_rw [diagonal_inner];exact h.2.1 _
  · intro u
    rw [integral_map (diag_m d).aemeasurable (show Continuous (fun y:EV p=>⟪y,u⟫^2) by fun_prop).measurable.aestronglyMeasurable]
    simp_rw [diagonal_inner]
    apply le_trans _ (h.2.2 (diag d u))
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg lp (norm_nonneg _)) (coord_equivNorm d lp lo hi u).1 2) kp

theorem core_components (ν:Measure (EV p)){B κ:ℝ}(h:coreProperty ν B κ):
    (∀ᵐx ∂ν,∀i,|x i|≤B) ∧ (∀i,∫x,x i ∂ν=0):=by
  refine ⟨h.1.mono (fun x hx i=>(show |x i|≤‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hx),?_⟩
  intro i
  simpa [EuclideanSpace.inner_single_right] using h.2.1 (EuclideanSpace.single i (1:ℝ))

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.core_scaled
