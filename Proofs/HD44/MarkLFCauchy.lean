import HD44.MarkLFAnalytic
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

variable {f g : Ω → ℂ}
theorem extract_one (hf : Bdd f) (hg : Bdd g) (rp : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ ≤ R → ‖∫ x,f x * Complex.exp (z*g x) ∂μ‖ ≤ B) :
    ‖∫ x,f x * g x ∂μ‖ ≤ B/R := by
  let F := fun z : ℂ => ∫ x,f x * Complex.exp (z*g x) ∂μ
  have hm : Differentiable ℂ F := fun z => (mark_deriv hf hg z).differentiableAt
  have d : deriv F 0 = ∫ x,f x * g x ∂μ := by
    simpa [F] using (mark_deriv (μ:=μ) hf hg 0).deriv
  rw [←d]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp hm.diffContOnCl
  intro z hz
  exact h z (le_of_eq (by simpa [Metric.mem_sphere] using hz))

/-- Mark occurrences separately. Even if two slots coincide, extracting one
derivative for each occurrence incurs no multiplicity factorial. -/
theorem extract {G : ι → Ω → ℂ} (hf : Bdd f) (hg : ∀ i, Bdd (G i)) (rp : 0 < R)
    (S : Finset ι)
    (h : ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ R) →
      ‖∫ x,f x * Complex.exp (∑ j ∈ S,z j*G j x) ∂μ‖ ≤ B) :
    ‖∫ x,f x * (∏ j ∈ S,G j x) ∂μ‖ ≤ B/R^S.card := by
  induction S using Finset.induction_on generalizing f B with
  | empty => simpa using h (fun _ => 0) (fun j => by simpa using rp.le)
  | @insert i S hi ih =>
    have app (z : ι → ℂ) (hz : ∀ j, ‖z j‖ ≤ R) :
        ‖∫ x,(f x * G i x) * Complex.exp (∑ j ∈ S,z j*G j x) ∂μ‖ ≤ B/R := by
      let base := fun x => f x * Complex.exp (∑ j ∈ S,z j*G j x)
      have hb : Bdd base := hf.mul (Bdd.sum (h:=fun j x => z j*G j x)
        (fun j => (Bdd.const _).mul (hg j)) S).ex
      have e (x : Ω) : f x*G i x*Complex.exp (∑ j ∈ S,z j*G j x) = base x*G i x := by
        unfold base;ring
      simp_rw [e]
      refine extract_one hb (hg i) rp ?_
      intro u hu
      let w := Function.update z i u
      have hw : ∀ j, ‖w j‖ ≤ R := by
        intro j;by_cases hj : j = i
        · simpa [w,hj] using hu
        · simpa [w,hj] using hz j
      have d (x) : base x * Complex.exp (u*G i x) =
          f x * Complex.exp (∑ j ∈ insert i S,w j*G j x) := by
        have hs : ∑ j ∈ S,w j*G j x = ∑ j ∈ S,z j*G j x := by
          apply sum_congr rfl
          intro j hj
          have q : j ≠ i := by rintro rfl;contradiction
          rw [show w j = z j from Function.update_of_ne q _ _]
        rw [sum_insert hi,hs,show w i = u from Function.update_self ..,Complex.exp_add]
        unfold base;ring
      simp_rw [d]
      exact h _ hw
    have tr := ih (hf.mul (hg i)) app
    simp only [prod_insert hi,card_insert_of_not_mem hi,pow_succ',←div_div,mul_assoc] at tr ⊢
    exact tr

end HD44.Six.MarkLF
