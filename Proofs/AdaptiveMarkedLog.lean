import ScalarSignedLog
import CurveEvents
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open Specification Experiments CutProjection ProjectionDisk OperatorCylinder EndpointVariance
set_option maxHeartbeats 800000

def src {p:ℕ} (P:RowLaw p) (j:Fin p) (τ α β:ℝ):ℝ :=
  ∫x:Vec p,exp (α*truncate τ (x j)+β*((truncate τ (x j))^2-1)) ∂(P:Measure _)

theorem signed_skew_bound {p} (P:RowLaw p) (j:Fin p) {q M:ℝ} (hq:3≤q) (mo:momentBound P q M):
    |∫x:Vec p,(x j)^3 ∂(P:Measure _)|≤1+M := by
  have a (x:Vec p):|(x j)^3|≤1+|x j|^q := by
    rw [abs_pow];by_cases h:1≤|x j|
    · have hq':|x j|^3≤|x j|^q:=by rw [←rpow_natCast];exact rpow_le_rpow_of_exponent_le h hq
      linarith
    · linarith [pow_le_one₀ (abs_nonneg (x j)) (le_of_not_ge h) (n:=3),rpow_nonneg (abs_nonneg (x j)) q]
  have it:Integrable (fun x:Vec p=>1+|x j|^q) (P:Measure _):=(integrable_const (1:ℝ)).add (mo j).1
  have I:Integrable (fun x:Vec p=>|(x j)^3|) (P:Measure _):=it.mono' ((measurable_pi_apply j).pow_const 3).abs.aestronglyMeasurable
      (ae_of_all _ fun x=>by change ‖|(x j)^3|‖≤1+|x j|^q;rw [Real.norm_eq_abs,abs_abs];exact a x)
  apply abs_integral_le_integral_abs.trans
  have b:=integral_mono I it a
  have v:=integral_add (integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)) (mo j).1
  change (∫x:Vec p,1+|x j|^q ∂(P:Measure _))=_ at v
  rw [v,integral_const,measureReal_univ_eq_one,one_smul] at b
  linarith [(mo j).2]

/-- Arbitrary bounded real offset of the square source, at the original scalar
cutoff, with its signed affine-in-offset cubic and the fractional-moment remainder. -/
theorem rowlog {q M:ℝ} (hq:3≤q) (q4:q≤4) (M0:0≤M):
    ∃C:ℝ,0<C ∧ ∀ᶠ τ:ℝ in atTop,∀ {p:ℕ} (P:RowLaw p) (j:Fin p) (α β:ℝ),
      momentBound P q M → standardRows P → |α| *τ≤1 → |β| *τ^2≤3 →
      let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
      let G:=α^2/2+(α*β+α^3/6)*γ
      |Real.log (src P j τ α β)-G|≤C*τ^(-q) := by
  let K:=(24+136*exp 4/24)*((1+M)*4^8)
  let B:=1+4*(1+M)
  have Kp:0<K:=by dsimp [K];positivity
  have Bp:0<B:=by dsimp [B];positivity
  let C:=K+(B+K)^2
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(B+K))] with τ ht large
  intro p P j α β mo st boundA boundB γ G
  have tp:0<τ:=by linarith
  let E:=4/τ
  have ep:0≤E:=by dsimp [E];positivity
  have sa:sourceMass {j} (fun _=>(α:ℂ))≤E:=by
    simp only [sourceMass,Finset.sum_singleton,Complex.norm_real,Real.norm_eq_abs]
    exact (le_div_iff₀ tp).mpr (by linarith)
  have sb:2*sourceMass {j} (fun _=>(β:ℂ))≤E^2:=by
    simp only [sourceMass,Finset.sum_singleton,Complex.norm_real,Real.norm_eq_abs,E,div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos tp)).mpr;nlinarith only [boundB]
  have cut (y:Vec p):|truncate τ (y j)|≤τ :=by unfold truncate;split_ifs with h <;> simp [h,tp.le]
  have Q (y:Vec p):|(truncate τ (y j))^2-1|≤τ^2:=by
    have b:=pow_le_pow_left₀ (abs_nonneg _) (cut y) 2;rw [sq_abs] at b
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (truncate τ (y j)),ht,sq_nonneg (τ-1)],by linarith⟩
  let F (y:Vec p):=α*truncate τ (y j)+β*((truncate τ (y j))^2-1)
  have bd (y:Vec p):|F y|≤4:=by
    apply (abs_add_le ..).trans;rw [abs_mul,abs_mul]
    linarith [mul_le_mul_of_nonneg_left (cut y) (abs_nonneg α),mul_le_mul_of_nonneg_left (Q y) (abs_nonneg β)]
  have z:=adaptive_log_control P {j} (Finset.singleton_nonempty _) (fun _=>(α:ℂ)) (fun _=>(β:ℂ)) ht hq q4 mo
    (by norm_num : (1:ℝ)≤4) ep (by dsimp [E];field_simp) sa sb (by norm_num : (0:ℝ)≤4)
  have js:=signed_scalar_raw P j (α:ℂ) (β:ℂ) hq mo st
  have gH:|γ|≤1+M:=signed_skew_bound P j hq mo
  have α0:=abs_nonneg α
  have ab2:|α|^2*τ^2≤1:=by simpa only [mul_pow,one_pow] using pow_le_pow_left₀ (mul_nonneg α0 tp.le) boundA 2
  have ab3:|α|^3*τ^3≤1:=by simpa only [mul_pow,one_pow] using pow_le_pow_left₀ (mul_nonneg α0 tp.le) boundA 3
  have ab3':|α|^3*τ^2≤1:=by nlinarith only [ab3,mul_nonneg (mul_nonneg (pow_nonneg α0 3) (sq_nonneg τ)) (sub_nonneg.mpr ht)]
  have ab:|α| *|β| *τ^2≤3:=by
    have a1:|α|≤1:=(le_mul_of_one_le_right α0 ht).trans boundA
    convert (mul_le_mul a1 boundB (mul_nonneg (abs_nonneg β) (sq_nonneg τ)) zero_le_one) using 1 <;> ring
  have G2:|G|≤B/τ^2:=by
    dsimp only [G];apply (abs_add_le ..).trans
    rw [abs_div,abs_of_nonneg (sq_nonneg α),abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    have m:|α*β+α^3/6|≤|α| *|β|+|α|^3/6:=by apply (abs_add_le (α*β) (α^3/6)).trans_eq;rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
    apply (le_div_iff₀ (sq_pos_of_pos tp)).mpr
    rw [←sq_abs α];dsimp only [B]
    have e:=mul_le_mul m gH (abs_nonneg _) (by positivity)
    have ee:=mul_le_mul_of_nonneg_right e (sq_nonneg τ)
    nlinarith only [M0,ab2,ee,mul_le_mul_of_nonneg_right ab (show 0≤1+M by linarith),mul_le_mul_of_nonneg_right ab3' (show 0≤1+M by linarith)]
  have tz:0<τ^(-q):=rpow_pos_of_pos tp _
  have t2:τ^(-q)≤(τ^2)⁻¹:=by
    rw [←rpow_natCast τ 2,←rpow_neg tp.le];apply rpow_le_rpow_of_exponent_le ht;norm_num;linarith
  have t4:(τ^2)⁻¹^2≤τ^(-q):=by
    rw [←inv_pow,←pow_mul,inv_pow];change (τ^4)⁻¹≤τ^(-q);rw [←rpow_natCast τ 4,←rpow_neg tp.le];apply rpow_le_rpow_of_exponent_le ht;norm_num;linarith
  have γ2:|G|+K*τ^(-q)≤(B+K)*(τ^2)⁻¹:=by rw [add_mul];exact add_le_add (by simpa [div_eq_mul_inv] using G2) (mul_le_mul_of_nonneg_left t2 Kp.le)
  have small:|G|+K*τ^(-q)≤1/2:=by
    apply γ2.trans;rw [←div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos tp)]
    have pp:τ≤τ^2:=by rw [pow_two];exact le_mul_of_one_le_right tp.le ht
    calc
      B+K = (1/2:ℝ)*(2*(B+K)) := by ring
      _ ≤ (1/2:ℝ)*τ := mul_le_mul_of_nonneg_left large (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left pp (by norm_num)
  have eqG: (α:ℂ)^2/2+((α:ℂ)*(β:ℂ)+(α:ℂ)^3/6)*(γ:ℂ)=(G:ℂ):=by dsimp [G];push_cast;ring
  have eqF (y:Vec p):complexLinear {j} (fun _=>(α:ℂ)) τ y+complexSquares {j} (fun _=>(β:ℂ)) τ y=(F y:ℂ):=by simp [complexLinear,complexSquares,F]
  dsimp only at z js
  rw [js,eqG] at z
  simp only [Finset.card_singleton,Nat.cast_one,one_mul,Complex.norm_real,Real.norm_eq_abs] at z
  have MZ:0<src P j τ α β:=by
    have m:Measurable (fun y: Vec p=>truncate τ (y j)):=by unfold truncate;exact (measurable_pi_apply j).ite (measurableSet_le (measurable_pi_apply _).abs measurable_const) measurable_const
    have ff:Measurable F:=(measurable_const.mul m).add (measurable_const.mul ((m.pow_const 2).sub measurable_const))
    change 0<∫ y,exp (F y) ∂(P:Measure (Vec p))
    apply integral_exp_pos
    apply (integrable_const (μ:=(P:Measure (Vec p))) (exp 4)).mono' ff.exp.aestronglyMeasurable
    apply ae_of_all;intro y;change ‖exp (F y)‖≤exp 4
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (abs_le.mp (bd y)).2
  have eqcost:(24+136*exp 4/24)*((1+M)*4^8*τ^(-q))=K*τ^(-q):=by dsimp [K];ring
  simp_rw [eqF] at z
  rw [eqcost] at z
  have res:=(z (fun y=> (le_abs_self (F y)).trans (bd y)) small).2
  have er:(∫y:Vec p,Complex.exp (F y:ℂ) ∂(P:Measure _))=(src P j τ α β:ℂ):=by simp only [←Complex.ofReal_exp,integral_complex_ofReal];rfl
  rw [er,←Complex.ofReal_log MZ.le,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at res
  apply res.trans
  have sq:=pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (mul_nonneg Kp.le tz.le)) γ2 2
  rw [mul_pow] at sq
  have p:=mul_le_mul_of_nonneg_left t4 (sq_nonneg (B+K))
  exact (add_le_add_left (sq.trans p) _).trans_eq (by dsimp [C];ring)
end SelfNormalized.AdaptiveMarks
end
