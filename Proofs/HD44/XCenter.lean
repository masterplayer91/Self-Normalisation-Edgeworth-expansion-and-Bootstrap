import HD44.XMoment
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


variable {R : Ω → ℂ} {y σ a : ℂ}
theorem centered_id (g : RawGraded μ X Y Z W t r e)
    (iy : expect μ Y = 0) (iz : expect μ Z = 0)
    (i4 : Integrable (fun x => p4 (X x) (Y x) 0 0) μ)
    (hy : ∀ x, R x = Y x + y) :
    a2 μ X Y = ∫ x, X x^2/2 ∂μ ∧
    expect μ (fun x => X x^3/6 + X x*R x) = a3 μ X Y Z + (∫ x, X x ∂μ)*y ∧
    expect μ (fun x => p4 (X x) (R x) 0 0) =
      h2 (a2 μ X Y) (a4 μ X Y 0 0) + (a2 μ X Y+y)^2/2 := by
  have mx := g.mx
  have ix := (g.moment (m:=2) (by decide)
    (show Measurable (fun x => X x^2/2) by fun_prop) zero_le_one
    (g.bounds.mono fun x hx => by rw [norm_div,norm_pow,Complex.norm_ofNat]
                                  linarith [pow_le_pow_left₀ (norm_nonneg _) hx.2.1 2,
                                    sq_nonneg ‖X x‖])).1
  have ha : a2 μ X Y = expect μ (fun x => X x^2/2) := by
    rw [a2,←expect_eq g.symbols.2.1.1]; simp only [p2,E_add,iy,add_zero]
  refine ⟨ha.trans (expect_eq ix),?_,?_⟩
  · rw [a3,←expect_eq g.symbols.2.2.1.1,←expect_eq g.symbols.1]
    simp only [p3,hy,mul_add,E_add,E_right,iz,add_zero]
    ring
  · simp only [ha,h2,a4,Pi.zero_apply,←expect_eq i4]
    have h (x : Ω) : p4 (X x) (R x) 0 0 =
        p4 (X x) (Y x) 0 0 + (X x^2/2)*y + Y x*y + y^2/2 := by
      rw [hy]; unfold p4;ring
    simp only [h,E_add,E_right,expect_const,iy]
    ring

theorem sq_lip {a b : ℂ} {h : ℝ} (ab : ‖a‖ ≤ 2) (ba : ‖b‖ ≤ 4)
    (diff : (n:ℝ)*‖a-b‖ ≤ h) : ‖(n:ℂ)*((a^2-b^2)/2)‖ ≤ 3*h := by
  rw [sq_sub_sq,norm_mul,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast]
  have d := mul_le_mul_of_nonneg_left ((norm_add_le a b).trans (add_le_add ab ba))
    (show 0 ≤ (n:ℝ)*‖a-b‖ by positivity)
  linarith

theorem modified_close [NeZero n] (g : RawGraded μ X Y Z W t r e)
    (iy : expect μ Y = 0) (iz : expect μ Z = 0)
    (hy : ∀ x, R x = Y x + y) (up : 0 < u) (ul : u ≤ 1)
    (small : 128*((n:ℝ)*r^3) ≤ u) (six : 128*((n:ℝ)*r^6) ≤ u^4)
    (err : n * ‖∫ x,X x ∂μ‖ ≤ u^4)
    (ha : n * ‖(∫ x, X x^2/2 ∂μ)-a‖ ≤ u^4)
    (hs : n * ‖y-σ‖ ≤ u^4) (yo : ‖y‖ ≤ 1) :
    n * ‖a2 μ X Y-a‖ ≤ u^4 ∧
    ‖evenBase n (a2 μ X Y) (a3 μ X Y Z) (a4 μ X Y 0 0) - modified n μ X R a σ‖ ≤ 9*u^4 ∧
    ‖modified n μ X R a σ - 1‖ ≤ 11*u^2 ∧
    ‖oddSlot n (a3 μ X Y Z) (cross4 μ X Z) (cross5 μ X Y Z)‖ ≤ 2*u^3 := by
  obtain ⟨aa,bb,cc,dd,i4⟩ := g.sizes up small six
  obtain ⟨eq₁,eq₂,eq₃⟩ := centered_id g iy iz i4 hy
  rw [←eq₁] at ha
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hu := pow_le_one₀ up.le ul (n:=4)
  have da : (n:ℝ)*‖a2 μ X Y+y-(a+σ)‖ ≤ 2*u^4 := by
    rw [add_sub_add_comm]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg n)).trans
      (by linarith)
  have ea := (norm_add_le _ _).trans (add_le_add aa yo)
  have sa : ‖a+σ‖ ≤ 4 := by
    have d := (le_mul_of_one_le_left (norm_nonneg _) nn).trans da
    rw [←sub_sub_self (a2 μ X Y+y) (a+σ)]
    exact (norm_sub_le _ _).trans (by linarith only [ea,d,hu])
  have ca := sq_lip (by linarith only [ea] : ‖a2 μ X Y+y‖ ≤ 2) sa da
  let b := (n:ℂ)*a3 μ X Y Z
  let d := (n:ℂ)*(a3 μ X Y Z + (∫ x, X x ∂μ)*y)
  have db : ‖b-d‖ ≤ u^4 := by
    rw [show b-d = -((n:ℂ)*(∫ x, X x ∂μ)*y) by unfold b d; ring,norm_neg,norm_mul,norm_mul,Complex.norm_natCast]
    exact (mul_le_of_le_one_right (by positivity) yo).trans err
  have sd : ‖d‖ ≤ 4 := by
    have sb : ‖b‖ ≤ u := bb
    rw [←sub_sub_self b d]
    exact (norm_sub_le _ _).trans (by linarith only [db,sb,ul,hu])
  have cb := sq_lip (n:=1) (show ‖b‖ ≤ 2 from bb.trans (by linarith)) sd
    (by simpa using db : ((1:ℕ):ℝ)*‖b-d‖ ≤ u^4)
  simp only [Nat.cast_one,one_mul] at cb
  have close : ‖evenBase n (a2 μ X Y) (a3 μ X Y Z) (a4 μ X Y 0 0) - modified n μ X R a σ‖ ≤ 9*u^4 := by
    rw [modified,eq₂,eq₃]
    apply le_trans _ (show 3*(2*u^4)+3*u^4 ≤ 9*u^4 by linarith)
    refine le_trans ?_ (add_le_add ca cb)
    rw [←norm_neg,show -(evenBase n (a2 μ X Y) (a3 μ X Y Z) (a4 μ X Y 0 0) -
      (1 + (n:ℂ) * (h2 (a2 μ X Y) (a4 μ X Y 0 0) + (a2 μ X Y+y)^2/2 - (a+σ)^2/2) + d^2/2)) =
      (n:ℂ)*(((a2 μ X Y+y)^2-(a+σ)^2)/2) - (b^2-d^2)/2 by unfold evenBase b;ring]
    exact norm_sub_le _ _
  refine ⟨ha,close,?_,dd⟩
  have ev : ‖evenBase n (a2 μ X Y) (a3 μ X Y Z) (a4 μ X Y 0 0) - 1‖ ≤ 2*u^2 := by
    unfold evenBase
    rw [add_assoc,add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    linarith [pow_le_pow_left₀ (norm_nonneg _) bb 2,sq_nonneg u]
  rw [norm_sub_rev] at close
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add close ev).trans (by linarith [pow_le_pow_of_le_one up.le ul (by decide : 2 ≤ 4)]))

end HD44.Six.Counts.SparseRank.Pop
