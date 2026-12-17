import SignedRowJetPrice
import RetainedSixthBudget
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open BootstrapInterpolation CubeTensorMoments
variable {Ω E:Type*}[MeasurableSpace Ω][NormedAddCommGroup E][NormedSpace ℝ E]

/-- Signed one-row pricing after extracting the fourth-degree coefficient.
The rate is linear in the sixth moment, including the binomial factor n. -/
theorem integrated_first_defect (μ:Measure Ω)[IsProbabilityMeasure μ](n:ℕ)[NeZero n]{h H:ℝ}
    (hp:0≤h)(sc:(n:ℝ)*h^2=1)(Hp:0≤H)(W:Ω→ℝ)(wp:∀x,0≤W x)
    (wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ)
    (f:Bool→Ω→E→ℝ)(v:Bool→Ω→E)(bd:∀b x,‖v b x‖≤h*W x)
    (smooth:∀b w,ContDiff ℝ 10 (f b w))
    (bound:∀b w,∀s∈RowBox,‖iteratedFDeriv ℝ 6 (f b w) (axisPoint 0 (v b w) 0 0 s 0 0)‖≤H)
    (odd:∀b w i, (i=3 ∨ i=5)→ rowCoefficient i 0 (rowPlanePath (f b w) 0 (v b w) 0)=0)
    (sgn:Bool→ℝ)(unit:∀b,|sgn b|≤1):
    (n:ℝ)*|∑b:Bool,sgn b*(∫w,onePriceRem (f b w) 0 (v b w) ∂μ)|≤
      2*H*(∫x,W x^6 ∂μ)/(n:ℝ)^2:=by
  let J:=∫x,W x^6 ∂μ
  have per(b:Bool):|∫w,onePriceRem (f b w) 0 (v b w) ∂μ|≤H*h^6*J:=by
    have q:=norm_integral_le_of_norm_le (f:=fun w=>onePriceRem (f b w) 0 (v b w)) ((wi 6 (by decide)).const_mul (H*h^6))
    rw [Real.norm_eq_abs,integral_const_mul] at q
    apply q;filter_upwards with w
    rw [Real.norm_eq_abs]
    have e:=one_row_price (f b w) (smooth b w) 0 (v b w) Hp (bound b w) (odd b w 3 (Or.inl rfl)) (odd b w 5 (Or.inr rfl))
    apply e.trans
    calc _ ≤H*(h*W w)^6:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bd b w) _) Hp
         _ = _ :=by ring
  have sum:|∑b:Bool,sgn b*(∫w,onePriceRem (f b w) 0 (v b w) ∂μ)|≤2*(H*h^6*J):=by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _:Bool=>H*h^6*J) (fun b _=>?_)).trans_eq ?_
    · simp
    · rw [abs_mul];exact (mul_le_mul (unit b) (per b) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have id:(n:ℝ)^3*h^6=1:=by rw [show h^6=(h^2)^3 by ring,←mul_pow,sc,one_pow]
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  apply (mul_le_mul_of_nonneg_left sum np.le).trans_eq
  rw [eq_div_iff ((sq_pos_of_pos np).ne')]
  calc _ = 2*H*J*((n:ℝ)^3*h^6):=by ring
       _ = _:=by rw [id,mul_one]

abbrev PairChoice:=Fin 2→Bool
/-- Signed two-row pricing after the (3,3) coefficient is removed. Under an
assumed variance budget the fourth- and third/fifth-moment contributions cost
only one sixth moment, for all four real/Gaussian branches together. -/
theorem integrated_second_defect_slots (μ:Measure Ω)[IsProbabilityMeasure μ](n:ℕ)[NeZero n]{h H:ℝ}
    (hp:0≤h)(sc:(n:ℝ)*h^2=1)(Hp:0≤H)(W:Ω→ℝ)(wp:∀x,0≤W x)
    (wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ)
    (f:PairChoice→(Ω×Ω)→E→ℝ)(v:Fin 2→Bool→Ω→E)(bd:∀i b x,‖v i b x‖≤h*W x)
    (smooth:∀b w,ContDiff ℝ 10 (f b w))
    (bound:∀b (w:Ω×Ω),∀s∈RowBox,∀t∈RowBox,‖iteratedFDeriv ℝ 8 (f b w)
      (axisPoint 0 (v 0 (b 0) w.1) (v 1 (b 1) w.2) 0 s t 0)‖≤H)
    (odd:∀b (w:Ω×Ω) i j,(i=4 ∧ j=3 ∨ i=3 ∧ j=4)→ rowCoefficient i j
      (rowPlanePath (f b w) 0 (v 0 (b 0) w.1) (v 1 (b 1) w.2))=0)
    (sgn:PairChoice→ℝ)(unit:∀b,|sgn b|≤1):
    let Rem:=fun b (w:Ω×Ω)=>twoPriceRem (f b w) 0 (v 0 (b 0) w.1) (v 1 (b 1) w.2)
    (n.choose 2:ℝ)*|∑b:PairChoice,sgn b*(∫w,Rem b w ∂μ.prod μ)|≤
      12*H*(∫x,W x^2 ∂μ)*(∫x,W x^6 ∂μ)/(n:ℝ)^2:=by
  intro Rem
  let M:=fun j:ℕ=>∫x,W x^j ∂μ
  have pos(i):0≤M i:=integral_nonneg (fun _=>pow_nonneg (wp _) _)
  let mon:=fun (i j:ℕ)(w:Ω×Ω)=>W w.1^i*W w.2^j
  have im(i j:ℕ)(l:i≤6)(r:j≤6):Integrable (mon i j) (μ.prod μ):=(wi i l).mul_prod (wi j r)
  have val(i j:ℕ):(∫w,mon i j w ∂μ.prod μ)=M i*M j:=integral_prod_mul (μ:=μ) (ν:=μ) (fun x=>W x^i) (fun y=>W y^j)
  let G:=fun w:Ω×Ω=>mon 5 3 w+mon 4 4 w+mon 3 5 w
  have iG:Integrable G (μ.prod μ):=((im 5 3 (by decide) (by decide)).add (im 4 4 (by decide) (by decide))).add (im 3 5 (by decide) (by decide))
  have vG:(∫w,G w ∂μ.prod μ)=M 3*M 5+M 4^2+M 5*M 3:=by
    have e:=integral_add ((im 5 3 (by decide) (by decide)).add (im 4 4 (by decide) (by decide))) (im 3 5 (by decide) (by decide))
    simp only [Pi.add_apply] at e
    change (∫w,mon 5 3 w+mon 4 4 w+mon 3 5 w ∂μ.prod μ)=_
    rw [e,integral_add (im 5 3 (by decide) (by decide)) (im 4 4 (by decide) (by decide)),val,val,val];ring
  have one(b:PairChoice)(w:Ω×Ω):|Rem b w|≤H*h^8*G w:=by
    have p:=two_row_price (f b w) (smooth b w) 0 _ _ Hp (bound b w) (odd b w 4 3 (Or.inl ⟨rfl,rfl⟩)) (odd b w 3 4 (Or.inr ⟨rfl,rfl⟩))
    have w₁:=wp w.1;have w₂:=wp w.2
    apply p.trans
    calc _ ≤H*(h*W w.1)^5*(h*W w.2)^3+H*(h*W w.1)^4*(h*W w.2)^4+H*(h*W w.1)^3*(h*W w.2)^5:=by gcongr <;> first | apply bd | positivity
         _ = _:=by dsimp only [G,mon];ring
  have per(b:PairChoice):|∫w,Rem b w ∂μ.prod μ|≤H*h^8*(M 3*M 5+M 4^2+M 5*M 3):=by
    have q:=norm_integral_le_of_norm_le (f:=Rem b) (iG.const_mul (H*h^8)) (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using one b w))
    rw [integral_const_mul,vG,Real.norm_eq_abs] at q;exact q
  have sum:|∑b:PairChoice,sgn b*(∫w,Rem b w ∂μ.prod μ)|≤4*(H*h^8*(M 3*M 5+M 4^2+M 5*M 3)):=by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _:PairChoice=>H*h^8*(M 3*M 5+M 4^2+M 5*M 3)) (fun b _=>?_)).trans_eq ?_
    · simp [PairChoice,Fintype.card_fin]
    · rw [abs_mul];exact (mul_le_mul (unit b) (per b) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ir:=retained_interpolation μ W wp wi
  have priced:=(retained_sixth_budget (n:=n) hp sc (pos 2) (pos 3) (pos 4) (pos 5) (pos 6) ir.1 ir.2.1 ir.2.2).2.1
  have final:=mul_le_mul_of_nonneg_left priced (show 0≤4*H by positivity)
  exact (mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg _)).trans (by convert final using 1 <;> ring)

theorem integrated_second_defect (μ:Measure Ω)[IsProbabilityMeasure μ](n:ℕ)[NeZero n]{h H:ℝ}
    (hp:0≤h)(sc:(n:ℝ)*h^2=1)(Hp:0≤H)(W:Ω→ℝ)(wp:∀x,0≤W x)
    (wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ)
    (f:PairChoice→(Ω×Ω)→E→ℝ)(v:Bool→Ω→E)(bd:∀b x,‖v b x‖≤h*W x)
    (smooth:∀b w,ContDiff ℝ 10 (f b w))
    (bound:∀b (w:Ω×Ω),∀s∈RowBox,∀t∈RowBox,‖iteratedFDeriv ℝ 8 (f b w)
      (axisPoint 0 (v (b 0) w.1) (v (b 1) w.2) 0 s t 0)‖≤H)
    (odd:∀b (w:Ω×Ω) i j,(i=4 ∧ j=3 ∨ i=3 ∧ j=4)→ rowCoefficient i j
      (rowPlanePath (f b w) 0 (v (b 0) w.1) (v (b 1) w.2))=0)
    (sgn:PairChoice→ℝ)(unit:∀b,|sgn b|≤1):
    let Rem:=fun b (w:Ω×Ω)=>twoPriceRem (f b w) 0 (v (b 0) w.1) (v (b 1) w.2)
    (n.choose 2:ℝ)*|∑b:PairChoice,sgn b*(∫w,Rem b w ∂μ.prod μ)|≤
      12*H*(∫x,W x^2 ∂μ)*(∫x,W x^6 ∂μ)/(n:ℝ)^2:=by
  exact integrated_second_defect_slots μ n hp sc Hp W wp wi f (fun _=>v) (fun _=>bd) smooth bound odd sgn unit

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.integrated_first_defect
#print axioms SelfNormalized.EmpiricalCalibration.integrated_second_defect
