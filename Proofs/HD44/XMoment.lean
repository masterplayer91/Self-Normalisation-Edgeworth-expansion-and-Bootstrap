import HD44.XEven
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open Uniform.Cubic.Weighted
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z W : Ω → ℂ} {t : Ω → ℝ} {r e u h H : ℝ}

variable {A B C D U V : ℂ}


def modified (n : ℕ) (μ : Measure Ω) (X R : Ω → ℂ) (a y : ℂ) :=
  1 + (n:ℂ) * (expect μ (fun x => p4 (X x) (R x) 0 0) - (a+y)^2/2) +
    ((n:ℂ)*expect μ (fun x => X x^3/6+X x*R x))^2/2

theorem RawGraded.sizes (g : RawGraded μ X Y Z W t r e) (up : 0 < u)
    (small : 128*((n:ℝ)*r^3) ≤ u) (six : 128*((n:ℝ)*r^6) ≤ u^4) :
    ‖a2 μ X Y‖ ≤ 1 ∧ ‖(n:ℂ)*a3 μ X Y Z‖ ≤ u ∧
    ‖(n:ℂ)*h2 (a2 μ X Y) (a4 μ X Y 0 0)‖ ≤ u^2 ∧
    ‖oddSlot n (a3 μ X Y Z) (cross4 μ X Z) (cross5 μ X Y Z)‖ ≤ 2*u^3 ∧
    Integrable (fun x => p4 (X x) (Y x) 0 0) μ := by
  have rp := g.rp
  have s₁ : 128 * ∑ _ : Fin n, r^3 ≤ u := by simpa using small
  have s₂ : 128 * ∑ _ : Fin n, r^6 ≤ u^4 := by simpa using six
  obtain ⟨b,c,d⟩ := mixed_size (u:=fun _ : Fin n => r) (fun _ => g.rp.le) up s₁ s₂
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b c d
  have am : ‖a2 μ X Y‖ ≤ (2*r)^2 := g.symbols.2.1.2
  have bm : ‖(n:ℂ)*a3 μ X Y Z‖ ≤ u := by
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left g.local_bounds.1 (by positivity : (0:ℝ) ≤ n)).trans
      (by linarith)
  have mx := g.mx
  have my := g.my
  have mz := g.mz
  have q := g.moment (m:=4) (by decide)
    (show Measurable (fun x => p4 (X x) (Y x) 0 0) by unfold p4; fun_prop)
    (by norm_num : (0:ℝ) ≤ 5) (g.bounds.mono fun x hx =>
      (symbol_bounds hx.1 hx.2.1 hx.2.2.1 (by simpa using pow_nonneg hx.1 3)
        (by simpa using pow_nonneg hx.1 4)).2.2.1)
  refine ⟨am.trans (pow_le_one₀ (by positivity) (by linarith [g.ru])), bm, ?_, ?_,q.1⟩
  · rw [norm_mul,Complex.norm_natCast,h2]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg n)).trans ?_
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    apply le_trans (b:= (n:ℝ) * (2*5*r^4 + ( (2*r)^2 )^2/2))
    · exact mul_le_mul_of_nonneg_left (add_le_add q.2
        (by gcongr)) (Nat.cast_nonneg _)
    · linarith [show 0 ≤ (n:ℝ)*r^4 by positivity]
  · have f := g.moment (m:=4) (by decide) (show Measurable (fun x => X x*Z x) by fun_prop)
      zero_le_one (g.bounds.mono fun x hx => by
        rw [norm_mul,one_mul,show t x^4 = t x*t x^3 by ring];
          exact mul_le_mul hx.2.1 hx.2.2.2.1 (norm_nonneg _) hx.1)
    have l := g.moment (m:=5) (by decide)
      (show Measurable (fun x => (X x^2/2+Y x)*Z x) by fun_prop)
      (by norm_num : (0:ℝ) ≤ 2) (g.bounds.mono fun x hx => by
        rw [norm_mul,show 2*t x^5 = 2*t x^2*t x^3 by ring]
        refine mul_le_mul ((norm_add_le _ _).trans ?_) hx.2.2.2.1 (norm_nonneg _) (by positivity)
        rw [norm_div,norm_pow,Complex.norm_ofNat]
        linarith [hx.2.2.1,pow_le_pow_left₀ (norm_nonneg _) hx.2.1 2,sq_nonneg (t x)])
    unfold oddSlot cross4 cross5
    rw [expect_eq f.1, expect_eq l.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul, norm_mul (n:ℂ) (∫ x, X x * Z x ∂μ),Complex.norm_natCast]
    calc
      _ ≤ (n:ℝ)*(2*2*r^5)+u*((n:ℝ)*(2*1*r^4)) := by gcongr <;> first | exact l.2 | exact f.2
      _ ≤ u^3+u*u^2 := by
        exact add_le_add (by linarith [show 0 ≤ (n:ℝ)*r^5 by positivity])
          (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (n:ℝ)*r^4 by positivity]) up.le)
      _ = _ := by ring

end HD44.Six.Counts.SparseRank.Pop
