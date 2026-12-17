import LiftGapFrame
import PrimitiveRowJitter
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments Specification EmpiricalCalibration PolynomialBandShift PolynomialJitter EmpiricalFrequency TrueBoundedComponent
variable {n p k d:ℕ}[NeZero n][NeZero p]
def jump (s:Target)(x:Rows n p):ℝ:=empirical x {y|maximum s y≤maximum s x}-leftRank s x
def profile (n p:ℕ)(b ρ B h:ℝ):ℝ:=
  let c:=(1-ρ^2)/(8*b^2)
  4*p*exp 1*(9*(n:ℝ)*B^3*h/c+(n:ℝ)*B/h*(exp (-c*n*b^2)+2*exp (-(n:ℝ)/2)))

theorem shift_control (x:Rows n p){A:ℝ}(bound:∀i,‖x i‖≤A)(j:Fin p):|centerShift x j|≤A:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  dsimp [centerShift]
  rw [abs_div,abs_neg,abs_of_pos np,div_le_iff₀ np,mul_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _=>(show |x i j|≤‖x i‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (x i) j).trans (bound i))

theorem recentered_same (x:Rows n p)(σ:Fin n→Fin n):centered (selected x σ)=centered (fun i=>x (σ i)):=by
  funext i j
  simp only [centered,selected,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (n:ℝ)≠0 by exact_mod_cast (NeZero.pos n).ne']

/-- Deterministic consequence of the finite-band good-sample event, invariant
under any initial column translation of the source data. -/
theorem good_jump (F:Frame p k d)(hd:2≤d)(x z:Rows n p)(s:Target)
    {a R K W ρ ρ' e A D h:ℝ}(good:goodSample F K W a R ρ e z)
    (small:e≤1)(W0:0≤W)(ap:0<a)(limit:ρ+e≤ρ')(rlo:0≤ρ')(rhi:ρ'<1)
    (fitEq:centered x=centered z)(A1:1≤A)(bounded:∀i,‖z i‖≤A)
    (Dlo:2*((1+2*A)*(2*a))≤D)(Dhi:(1+2*A)*D≤R)(hp:0<h)(hs:h≤1)(cut:1≤(3*(2*A)*h)*D):
    jump s x ≤ profile n p ((1+2*A)*(2*a)) ρ' (2*A) h:=by
  have A0:0≤A:=by linarith
  have cp:0<1+2*A:=by linarith
  have cE:fitted x=fitted z:=congrArg (fun y:Rows n p=>(EmpiricalTwoBands.indexLaw n).map y) fitEq
  apply fitted_jump_rate s x (mul_pos cp (mul_pos (by norm_num) ap)) Dlo rlo rhi _ (by linarith : 1≤2*A) _ hp hs cut
  · intro j u lo hi
    rw [cE]
    exact (fitted_shear_gap F hd z good small W0 A0 (shift_control z bounded) j u lo ((mul_le_mul_of_nonneg_left hi cp.le).trans Dhi)).trans limit
  · intro i;rw [fitEq]
    apply (pi_norm_le_iff_of_nonneg (by linarith)).2
    intro j
    have r:|z i j|≤A:=(show |z i j|≤‖z i‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (z i) j).trans (bounded i)
    have sc:=shift_control z bounded j
    change |z i j-(∑k,z k j)/(n:ℝ)|≤_
    rw [show z i j-(∑k,z k j)/(n:ℝ)=z i j+centerShift z j by unfold centerShift;ring]
    exact (abs_add_le ..).trans (by linarith)

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.good_jump
