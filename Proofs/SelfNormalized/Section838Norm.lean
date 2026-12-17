import SelfNormalized.Section838Contract
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
variable {l β:ℝ}
theorem quad_matrix (f:Table p →ₗ[ℝ] ℝ) (v:Table p):
    f v = ∑i,∑j,f (basisTable i j)*v i j:=by
  have he : v = ∑ i,∑ j,v i j • basisTable i j := by
    funext a b
    simp [Finset.sum_apply,Pi.smul_apply,basisTable,ite_and,mul_ite]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

theorem quad_norm (hl:0<l) (n:ℕ) (P:ProbabilityMeasure (Vec p))
    (F:Matrix (Fin p) (Fin p) ℝ) (s:ℝ):
    ∃ v : Table p, (∀i j, |v i j|≤1) ∧
    mass (qArray n P F s l) = gramResponse n P F s v / l := by
  let v:=fun i j=>pick (gramResponse n P F s (basisTable i j))
  refine ⟨v,fun i j=>pick_abs _,?_⟩
  rw [quad_matrix]
  simp only [mass,Fintype.sum_prod_type,qArray,apply_ite abs,abs_zero,Finset.sum_ite_eq',
    mem_univ,if_true,abs_div,abs_of_pos hl,v,pick_id,sum_div]

theorem cube_norm (hl:0<l) (n:ℕ) (P:ProbabilityMeasure (Vec p))
    (F:Matrix (Fin p) (Fin p) ℝ) (s:ℝ):
    ∃ σ:Fin p→Fin p→Fin p→ℝ, (∀i j l,|σ i j l|≤1) ∧
    mass (cArray n P F s l) = contract σ (rowFunction n P F s) / (l*√l) := by
  let σ:=fun i j k=>pick (EvenFit.One.Trilinear.coeff (rowFunction n P F s) i j k)
  refine ⟨σ,fun i j k=>pick_abs _,?_⟩
  rw [contract_apply]
  simp only [mass,Fintype.sum_prod_type,cArray,abs_div,abs_of_pos (by positivity : 0<l*√l),
    σ,pick_id,sum_div]

theorem lin_norm (β:ℝ) (n:ℕ) (P:ProbabilityMeasure (Vec p))
    (F:Matrix (Fin p) (Fin p) ℝ) (s:ℝ):
    ∃ v : Vec p, (∀i,|v i|≤1) ∧ mass (linearArray n P F s β) = β*linearResponse n P F s v := by
  let v:=fun i=>pick (linearArray n P F s β i)
  refine ⟨v,fun _=>pick_abs _,?_⟩
  rw [linear_expand]
  simp only [mass,v,pick_id]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
