import SelfNormalized.Section822Magnitude
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def packet (n:ℕ) (X Y:ℝ) := (n:ℝ)*(exp 1*(X+16*Y))
def bill (n:ℕ) (V B c R:ℝ) :=
  packet n (rawFee n V B c R 4) ((V^2/n)^2) +
    ((n:ℝ)*(exp 1*rawFee n V B c R 3))^2

theorem paired_power (n:ℕ) {f g q:ℂ} {m X Y Q:ℝ} (nm:1≤m*exp 1)
    (fp:‖f‖≤m) (gp:‖g‖≤m) (qp:‖Complex.exp q‖≤m) (qn:‖q‖≤Q)
    (ev:‖even f g-(1+q)‖≤X) (od:‖odd f g‖≤Y) :
    ‖even (f^n) (g^n)-Complex.exp q^n‖ ≤
       m^n*(packet n X (Q^2)+(n*(exp 1*Y))^2) := by
  have mn:=(norm_nonneg _).trans fp
  have xn:=(norm_nonneg _).trans ev
  have yn:=(norm_nonneg _).trans od
  have en : m ≤ m*exp 1 := le_mul_of_one_le_right mn (Real.one_le_exp (by norm_num))
  have te:=exp_base nm (qp.trans en) qn
  have e:‖even f g-Complex.exp q‖ ≤ m*(exp 1*(X+16*Q^2)) := by
    rw [show even f g-Complex.exp q=even f g-(1+q)+((1+q)-Complex.exp q) by ring]
    refine (norm_add_le ..).trans ?_
    linarith only [ev,te,le_mul_of_one_le_left xn nm]
  have o:‖odd f g‖≤m*(exp 1*Y):=by
    rw [←mul_assoc];exact od.trans (le_mul_of_one_le_left yn nm)
  have q':=(product_pair (univ:Finset (Fin n)) (fun _=>f) (fun _=>g) (fun _=>Complex.exp q)
    (fun _=>m) (fun _=>exp 1*(X+16*Q^2)) (fun _=>exp 1*Y)
    (fun _=>fp) (fun _=>gp) (fun _=>qp) (fun _=>by positivity) (fun _=>e) (fun _=>o)).2
  simpa only [prod_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,packet] using q'

end OrdinaryWildThreeHalves.EvenFit.Signed
