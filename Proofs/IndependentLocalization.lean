import IndependentFaces
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set
open scoped BigOperators
def rowBudget (q u v w x:ℝ):ℝ:=
  u*(1+|x|)^q+v*(1+|x|)^6+w*(1+|x|)^3

def logBudget (p:ℕ)(q u v w:ℝ):ℝ:=
  exp 36*(u*(ell p)^(q/2)+v*(ell p)^3+w*(ell p)^(3/2:ℝ))

theorem rowBudget_nonneg {q u v w x:ℝ}(hu:0≤u)(hv:0≤v)(hw:0≤w):
    0≤rowBudget q u v w x:=by unfold rowBudget;positivity

theorem weightLocalized {p:ℕ}(hp:0<p){q u v w x s:ℝ}(hq:0≤q)(q6:q≤6)(hu:0≤u)(hv:0≤v)(hw:0≤w)
    (hs:Gtail x≤s):rowBudget q u v w x*Gtail x≤logBudget p q u v w*(s+(p:ℝ)⁻¹):=by
  have tail:Gtail x≤exp (-|x|^2/2):=by rw [sq_abs];exact PositiveScalar.normal_min_tail x
  have gb (r:ℝ)(r0:0≤r)(r6:r≤6):=(logarithmicWeight hp (r:=r) r0 r6 (abs_nonneg x) (GtailNonneg _) hs tail)
  have t3:=gb 3 (by norm_num) (by norm_num)
  have t6:=gb 6 (by norm_num) (by norm_num)
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at t3
  rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,show ((6:ℕ):ℝ)/2=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at t6
  have h:=add_le_add (add_le_add (mul_le_mul_of_nonneg_left (gb q hq q6) hu)
    (mul_le_mul_of_nonneg_left t6 hv)) (mul_le_mul_of_nonneg_left t3 hw)
  unfold rowBudget logBudget
  convert h using 1 <;> ring_nf

def remoteFloor (w H:ℝ):ℝ:=(2+w*exp 9)*exp (-H^2/4)

theorem localToGlobal (F D:ℝ→ℝ)(fm:Monotone F)(fu:∀x,F x∈Icc 0 1)
    {q u v w H:ℝ}(hu:0≤u)(hv:0≤v)(hw:0≤w)(hH:0≤H)
    (small:rowBudget q u v w H≤1)
    (cor:∀x,|D x|≤w*(1+|x|)^3*Gtail x)
    (loc:∀x,|x|≤H→|F x-gaussianCdf x-D x|≤rowBudget q u v 0 x*Gtail x) (x:ℝ):
    |F x-gaussianCdf x|≤rowBudget q u v w x*Gtail x+remoteFloor w H ∧
    |F x-gaussianCdf x-D x|≤rowBudget q u v 0 x*Gtail x+remoteFloor w H:=by
  have r0:0≤remoteFloor w H:=by unfold remoteFloor;positivity
  have localG (y:ℝ)(hy:|y|≤H):|F y-gaussianCdf y|≤rowBudget q u v w y*Gtail y:=by
    calc _≤|F y-gaussianCdf y-D y|+|D y|:=by simpa using abs_sub_le (F y-gaussianCdf y) (D y) (0:ℝ)
         _≤_ :=(add_le_add (loc y hy) (cor y)).trans_eq (by unfold rowBudget;ring)
  by_cases hx:|x|≤H
  · exact ⟨(localG x hx).trans (le_add_of_nonneg_right r0),(loc x hx).trans (le_add_of_nonneg_right r0)⟩
  have qH: Gtail H=1-gaussianCdf H:=by rw [GtailAbs,abs_of_nonneg hH]
  have nh:Gtail (-H)=Gtail H:=by simp [GtailAbs]
  have neg:gaussianCdf (-H)=Gtail H:=by rw [GcdfNeg,qH]
  have q0:=GtailNonneg H
  have kp:=localG H (by rw [abs_of_nonneg hH])
  have kn:=localG (-H) (by simpa [abs_of_nonneg hH])
  rw [show rowBudget q u v w (-H)=rowBudget q u v w H by simp [rowBudget],nh] at kn
  have p1:=kp.trans (mul_le_of_le_one_left q0 small)
  have n1:=kn.trans (mul_le_of_le_one_left q0 small)
  have qr:=PositiveScalar.normal_min_tail H
  change Gtail H≤exp (-H^2/2) at qr
  have far:|F x-gaussianCdf x|≤2*exp (-H^2/2):=by
    apply (le_trans _ (mul_le_mul_of_nonneg_left qr (by norm_num : (0:ℝ)≤2)))
    rcases le_total 0 x with x0|x0
    · rw [abs_of_nonneg x0] at hx
      have xf:=fm (le_of_lt (lt_of_not_ge hx))
      have xg:=GcdfMono (le_of_lt (lt_of_not_ge hx))
      exact abs_le.mpr ⟨by linarith [(abs_le.mp p1).1,(GcdfUnit x).2],by linarith [(fu x).2]⟩
    · rw [abs_of_nonpos x0] at hx
      have xf:=fm (show x≤-H by linarith)
      have xg:=GcdfMono (show x≤-H by linarith)
      exact abs_le.mpr ⟨by linarith [(fu x).1],by linarith [(abs_le.mp n1).2,(GcdfUnit x).1]⟩
  have texp:exp (-H^2/2)≤exp (-H^2/4):=Real.exp_le_exp.mpr (by nlinarith [sq_nonneg H])
  have farD:|D x|≤w*exp 9*exp (-H^2/4):=by
    apply (cor x).trans
    have hpoly:(1+|x|)^3≤ exp (9+x^2/4):=by
      calc _ ≤(exp |x|)^3:=pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp |x|]) 3
           _ =exp (3*|x|):=by rw [←Real.exp_nat_mul];norm_num
           _ ≤_:=Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|x|/2-3),sq_abs x])
    have xh:=pow_le_pow_left₀ hH (le_of_lt (lt_of_not_ge hx)) 2
    rw [sq_abs] at xh
    calc _ ≤(w*exp (9+x^2/4))*exp (-x^2/2):=mul_le_mul (mul_le_mul_of_nonneg_left hpoly hw)
                      (PositiveScalar.normal_min_tail x) (GtailNonneg x) (mul_nonneg hw (exp_pos _).le)
         _ =w*exp 9*exp (-x^2/4):=by rw [mul_assoc,mul_assoc,←exp_add,←exp_add];congr 2;ring
         _ ≤_:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have ex:=mul_le_mul_of_nonneg_left texp (by norm_num : (0:ℝ)≤2)
  have q1:=mul_nonneg (rowBudget_nonneg (q:=q) (x:=x) hu hv hw) (GtailNonneg x)
  have q2:=mul_nonneg (rowBudget_nonneg (q:=q) (x:=x) hu hv (by norm_num : (0:ℝ)≤0)) (GtailNonneg x)
  constructor
  · unfold remoteFloor; nlinarith [mul_nonneg (mul_nonneg hw (exp_pos 9).le) (exp_pos (-H^2/4)).le]
  · exact (abs_sub _ _).trans ((add_le_add (far.trans ex) farD).trans (by unfold remoteFloor;nlinarith))

end SelfNormalized.IndependentExpansion
