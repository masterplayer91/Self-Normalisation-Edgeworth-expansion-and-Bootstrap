import UniformSignedTransport
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification EmpiricalGaussian

theorem small_signed_state {p:ℕ}(H H₀:Entries p)(v v₀:Vec p)(T T₀:Tensor3 p)
    {β J K L F:ℝ}(b0:0≤β)(b1:β≤1)(jp:0≤J)(kp:0≤K)(lp:0≤L)(fp:0≤F)
    (Hn:‖H‖^2≤J*β)(He:‖H-H₀‖≤J*β)(Vn:‖v₀‖^2≤L^2*K*β)(Ve:‖v-v₀‖≤F*β)
    (Tn:‖T₀‖^2≤K*β)(Te:‖T-T₀‖≤J*β):
    let d:SignedState p:=((H,v),T);let d₀:SignedState p:=((H₀,v₀),T₀)
    let C:=1+J+F+2*(L^2*K+F^2+K+J^2)
    ‖d‖^2≤C*β ∧ ‖d-d₀‖≤C*β:=by
  intro d d₀ C
  have b2:β^2≤β:=by nlinarith only [mul_le_mul_of_nonneg_left b1 b0]
  have addSq {E:Type}[NormedAddCommGroup E](x y:E){a c:ℝ}(ap:0≤a)(un:‖y‖^2≤c*β)(dev:‖x-y‖≤a*β):
      ‖x‖^2≤2*(c+a^2)*β:=by
    have nx:‖x‖≤‖y‖+a*β:=by linarith only [norm_le_insert' x y,dev]
    have co:=pow_le_pow_left₀ (norm_nonneg _) nx 2
    have e:=mul_le_mul_of_nonneg_left b2 (sq_nonneg a)
    nlinarith only [co,sq_nonneg (‖y‖-a*β),un,e]
  have V:=(addSq (E:=Vec p) v v₀ fp Vn Ve)
  have Z:=(addSq (E:=Tensor3 p) T T₀ jp Tn Te)
  have Cj:J≤C:=by dsimp [C];nlinarith only [fp,mul_nonneg (sq_nonneg L) kp,sq_nonneg F,kp,sq_nonneg J]
  have Cf:F≤C:=by dsimp [C];nlinarith only [jp,mul_nonneg (sq_nonneg L) kp,sq_nonneg F,kp,sq_nonneg J]
  have Cv:2*(L^2*K+F^2)≤C:=by dsimp [C];nlinarith only [jp,fp,kp,sq_nonneg J]
  have Ct:2*(K+J^2)≤C:=by dsimp [C];nlinarith only [jp,fp,mul_nonneg (sq_nonneg L) kp,sq_nonneg F]
  have hh:=Hn.trans (mul_le_mul_of_nonneg_right Cj b0)
  have vv:=V.trans (mul_le_mul_of_nonneg_right Cv b0)
  have tt:=Z.trans (mul_le_mul_of_nonneg_right Ct b0)
  constructor
  · change (max (max ‖H‖ ‖v‖) ‖T‖)^2≤_
    rw [max_def,max_def];split_ifs <;> assumption
  · change max (max ‖H-H₀‖ ‖v-v₀‖) ‖T-T₀‖≤_
    exact max_le (max_le (He.trans (mul_le_mul_of_nonneg_right Cj b0)) (Ve.trans (mul_le_mul_of_nonneg_right Cf b0))) (Te.trans (mul_le_mul_of_nonneg_right Cj b0))
#print axioms small_signed_state
end SelfNormalized.EmpiricalPrice
