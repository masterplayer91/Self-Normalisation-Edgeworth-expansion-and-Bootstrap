import SelfNormalized.Section818LinearEntry
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)

def matrixUnit (i j:Fin p):Table p:= fun a b=>if i=a then if j=b then 1 else 0 else 0

def coefficients (f:Table p→ₗ[ℝ]ℝ):Table p:=fun i j=>f (matrixUnit i j)

def contraction (H D:Table p):=∑i,∑j,H i j*D i j

theorem apply_table (f:Table p→ₗ[ℝ]ℝ) (D:Table p):
    f D=contraction (coefficients f) D:=by
  have d:(∑i,∑j,D i j • matrixUnit i j)=D:=by
    funext a b
    simp [sum_apply,Pi.smul_apply,matrixUnit,mul_ite]
  conv => lhs;rw [←d]
  simp only [map_sum,map_smul,contraction,coefficients,smul_eq_mul]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  exact mul_comm _ _

def priceTable (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (S:Finset (Fin p)) (t:ℝ):=coefficients (responseSlope P A S t (truncOrder (rate n p)))

theorem apply_rowwise [NeZero n] (H:Table p) (P:ProbabilityMeasure (Vec p)) (x:Rows n p):
    contraction H (gramDiff P x)=
      (∑i,contraction H (outer (x i) - pop id P))/(n:ℝ):=by
  have np:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  unfold contraction gramDiff
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j=>∑l,H j l*(outer (x i)-pop id P) j l),sum_div]
  apply sum_congr rfl;intro j _
  rw [sum_comm,sum_div]
  apply sum_congr rfl;intro l _
  simp only [raw,Pi.sub_apply,outer,id_eq,←mul_sum,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

end OrdinaryWildThreeHalves.EvenFit
end
