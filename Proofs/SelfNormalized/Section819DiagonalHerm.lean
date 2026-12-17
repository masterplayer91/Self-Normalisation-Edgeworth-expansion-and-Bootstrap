import SelfNormalized.Section818Gram
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)
open Section811
set_option maxHeartbeats 1400000
variable {k n p:ℕ} {P:ProbabilityMeasure (Vec p)}

theorem herm_one_real (i:Fin p) (w:Vec p):
    fitHerm (fitIndex i) w=w i:=by
  rw [fitHerm,prod_eq_single i]
  · simp [fitIndex,he]
  · intro j _ hji; simp [fitIndex,hji,he]
  · simp

theorem herm_two_real (i j:Fin p) (w:Vec p):
    fitHerm (fitIndex i + fitIndex j) w=w i*w j - if i=j then 1 else 0:=by
  by_cases eq:i=j
  · subst j
    rw [fitHerm,prod_eq_single i]
    · simp [fitIndex,he,pow_two]
    · intro j _ hji; simp [fitIndex,hji,he]
    · simp
  · rw [if_neg eq,sub_zero,←herm_one_real i w,←herm_one_real j w]
    unfold fitHerm
    rw [←prod_mul_distrib]
    apply prod_congr rfl;intro a _
    by_cases h:a=i
    · subst a; simp [fitIndex,eq,he]
    · simp [fitIndex,h,he]

theorem flinear_id (o:Orient p) (i:Fin p) (w:Vec p) :
    fitLinear (factor o 1 i) (reflect o w)=w i:=by
  simp [fitLinear,factor,Matrix.one_apply,ite_mul,mul_ite,herm_one_real,reflect,
    ←mul_assoc,←sq]

theorem fquad_id (o:Orient p) (i j:Fin p) (w:Vec p) :
    fitQuadratic (factor o 1 i) (factor o 1 j) (reflect o w)=w i*w j - if i=j then 1 else 0:=by
  simp [fitQuadratic,factor,Matrix.one_apply,ite_mul,mul_ite,herm_two_real,reflect]
  by_cases h:i=j
  · subst j
    simp only [ite_true]
    calc
      _ = pm (o i)^4 * (w i * w i) - pm (o i)^2 := by ring
      _ = _ := by simp
  · rw [if_neg h,sub_zero,sub_zero]
    calc
      _ = pm (o i)^2 * pm (o j)^2 * (w i*w j):=by ring
      _ = _:=by simp

end OrdinaryWildThreeHalves.EvenFit
