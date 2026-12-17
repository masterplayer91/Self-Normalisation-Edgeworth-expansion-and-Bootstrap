import SelfNormalized.Section835Deviation
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {M κ : ℝ} {P : ProbabilityMeasure (Fin p → ℝ)}
def originalBad (M D : ℝ) : Set (Rows n p) :=
  ⋃ j : Fin p, misses (fun x => x j) 1 D ∪ misses (fun x => (x j)^2-1) M D

theorem original_prob [NeZero n] [NeZero p] (data : dataClass P M κ K) (mn : 0 ≤ M) :
    (Base.sample P n).real (originalBad M (logSize n p)) ≤ (9+M)/n := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have po : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  let μ : Measure (Fin p → ℝ) := P
  let S := Base.sample P n
  have each (j : Fin p) :
      S.real (misses (fun x => x j) 1 (logSize n p) ∪
      misses (fun x => (x j)^2-1) M (logSize n p)) ≤ (9+M)/((n:ℝ)*p^2) := by
    obtain ⟨a,b,c,d⟩ := data.1 j
    let f := fun x : Fin p → ℝ => x j
    let h := fun x : Fin p → ℝ => (x j)^2-1
    have fm : Measurable f := measurable_pi_apply j
    have m : Measurable h := (fm.pow_const 2).sub measurable_const
    have s : Integrable (fun x => f x ^ 2) μ := by
      by_contra e
      change (∫ x,f x ^ 2 ∂μ) = 1 at b
      rw [integral_undef e] at b
      exact zero_ne_one b
    have fi : Integrable f μ := by
      refine ((integrable_const (1:ℝ)).add s).mono' fm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      change ‖f z‖ ≤ 1+(f z)^2
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f z+1)],by nlinarith [sq_nonneg (f z-1)]⟩
    have i : Integrable h μ := s.sub (integrable_const _)
    have z : (∫ x,h x ∂μ) = 0 := by
      unfold h
      rw [integral_sub s (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
      exact sub_eq_zero.mpr b
    have maj : Integrable (fun x => (x j)^4+1) μ := c.add (integrable_const _)
    have ii : Integrable (fun x => (h x)^2) μ := by
      refine maj.mono' (m.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      unfold h
      nlinarith only [sq_nonneg (x j)]
    have id : (fun x => h x ^ 2) = (fun x => (x j)^4-2*(x j)^2+1) := by
      funext x; unfold h;ring
    have cap : (∫ x,h x ^ 2 ∂μ) ≤ M := by
      change (∫ x,(x j)^2 ∂μ) = 1 at b
      change (∫ x,(x j)^4 ∂μ) ≤ M at d
      have c' : Integrable (fun x => (x j)^4) μ := c
      have b' : Integrable (fun x => 2*(x j)^2) μ := s.const_mul 2
      have t : Integrable (fun x => (x j)^4-2*(x j)^2) μ := c'.sub b'
      rw [id,integral_add t (integrable_const _),
        integral_sub c' b',integral_const_mul,b,integral_const,
        measureReal_univ_eq_one,one_smul]
      linarith only [d]
    have l := miss_price (n:=n) (p:=p) P f fm fi s a b.le zero_le_one
    have r := miss_price (n:=n) (p:=p) P h m i ii z cap mn
    exact (measureReal_union_le ..).trans ((add_le_add l r).trans_eq (by ring))
  refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun j _ => each j).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) np]
  linarith only [mul_le_mul_of_nonneg_left po (show 0 ≤ (n:ℝ)*p*(9+M) by positivity)]

#print axioms original_prob
end OrdinaryWildThreeHalves.Calibration.Endpoints
