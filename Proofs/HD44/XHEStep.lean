import HD44.XHEDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
variable {S : Finset ι} {G : ι → Ω → ℂ} {c : ℂ} {L : ι → ℂ} {Q : ι → ι → ℂ}

theorem qMark_step (S : Finset ι) {i : ι} (hi : i ∉ S)
    (c : ℂ) (L : ι → ℂ) (Q : ι → ι → ℂ) (z : ι → ℂ) (t : ℂ) :
    qMark (insert i S) c L Q (Function.update z i t) =
      qMark S c L Q z + t*qMark S (L i) (fun j => Q i j + Q j i) 0 z + t^2 * Q i i := by
  let w := Function.update z i t
  have ew (j : ι) (hj : j ∈ S) : w j = z j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have e₁ : ∑ j ∈ S,w j * L j = ∑ j ∈ S,z j * L j :=
    sum_congr rfl fun j hj => by rw [ew j hj]
  have e₂ : ∑ j ∈ S,w i*w j*Q i j = ∑ j ∈ S,t*z j*Q i j :=
    sum_congr rfl fun j hj => by rw [ew j hj,show w i = t from Function.update_self ..]
  have e₃ : ∑ j ∈ S, ∑ k ∈ insert i S,w j*w k*Q j k =
      (∑ j ∈ S,z j*t*Q j i) + ∑ j ∈ S, ∑ k ∈ S,z j*z k*Q j k := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [sum_insert hi,ew j hj,show w i = t from Function.update_self ..]
    exact congrArg (_ + ·) (sum_congr rfl fun k hk => by rw [ew k hk])
  have e₄ : t * (∑ j ∈ S,z j * (Q i j + Q j i)) =
      (∑ j ∈ S,t*z j*Q i j) + ∑ j ∈ S,z j*t*Q j i := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  change qMark (insert i S) c L Q w = _
  unfold qMark
  rw [sum_insert hi,e₁,sum_insert hi,e₃,sum_insert hi,e₂,
    show w i = t from Function.update_self ..]
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
  rw [mul_add t (L i),e₄]
  ring

theorem qMark_first (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Finset ι) {i : ι} (hi : i ∉ S)
    (hf : Bdd f) (hg : ∀ i, Bdd (G i))
    (bd : ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ 1) →
      ‖(∫ x,f x * Complex.exp (∑ j ∈ insert i S,z j*G j x) ∂μ) -
        qMark (insert i S) c L Q z‖ ≤ B) :
    ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ 1) →
      ‖(∫ x,f x * G i x * Complex.exp (∑ j ∈ S,z j*G j x) ∂μ) -
        qMark S (L i) (fun j => Q i j + Q j i) 0 z‖ ≤ B := by
  intro z hz
  let base := fun x => f x * Complex.exp (∑ j ∈ S,z j*G j x)
  have hb : Bdd base := hf.mul (Bdd.sum (h:=fun j x => z j*G j x)
    (fun j => (Bdd.const _).mul (hg j)) S).ex
  have e (x : Ω) : f x*G i x*Complex.exp (∑ j ∈ S,z j*G j x) = base x*G i x := by
    unfold base;ring
  let D := qMark S (L i) (fun j => Q i j + Q j i) 0 z
  let P := fun t : ℂ => qMark S c L Q z + t*D + t^2 * Q i i
  have dp : Differentiable ℂ P := by unfold P; fun_prop
  have hd : deriv P 0 = D := by
    have h := ((hasDerivAt_id' (0:ℂ)).mul_const D).const_add (qMark S c L Q z)
    simpa [P] using (h.add (((hasDerivAt_id' (0:ℂ)).pow 2).mul_const (Q i i))).deriv
  simp_rw [e]
  change ‖(∫ x,base x*G i x ∂μ) - D‖ ≤ B
  rw [←hd,←div_one B]
  refine High.extract_one hb (hg i) dp zero_lt_one ?_
  intro u hu
  let w := Function.update z i u
  have hw (j) : ‖w j‖ ≤ 1 := by
    by_cases hj : j = i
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
  have v := bd w hw
  rw [qMark_step S hi c L Q z u] at v
  exact v

end HD44.Six.Counts.SparseRank.Pop
