import HD44.XHEStep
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


private theorem peel {S : Finset ι} {l : ℕ} (h : l+1 ≤ S.card) :
    ∃ i T, i ∉ T ∧ S = insert i T ∧ l ≤ T.card := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  exact ⟨i,S.erase i,by simp,(insert_erase hi).symm,by rw [card_erase_of_mem hi];omega⟩

theorem qMark_extract (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Finset ι) (hf : Bdd f) (hg : ∀ i, Bdd (G i))
    (bd : ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ 1) →
      ‖(∫ x,f x * Complex.exp (∑ j ∈ S,z j*G j x) ∂μ) -
        qMark S c L Q z‖ ≤ B) :
    (S = ∅ → ‖(∫ x,f x * ∏ i ∈ S,G i x ∂μ) - c‖ ≤ B) ∧
    (∀ i, S = {i} → ‖(∫ x,f x * ∏ i ∈ S,G i x ∂μ) - L i‖ ≤ B) ∧
    (∀ i j, S = {i,j} → i ≠ j → ‖(∫ x,f x * ∏ i ∈ S,G i x ∂μ) - (Q i j + Q j i)‖ ≤ B) ∧
    (3 ≤ S.card → ‖∫ x,f x * ∏ i ∈ S,G i x ∂μ‖ ≤ B) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    simpa [qMark] using bd 0 (by simp)
  · rintro i rfl
    simpa [qMark] using qMark_first μ ∅ (i:=i) (by simp) hf hg bd 0 (by simp)
  · rintro i j rfl hi
    have h := qMark_first μ {j} (i:=i) (by simp [hi]) hf hg bd
    simpa [qMark,hi,mul_assoc] using
      qMark_first μ ∅ (i:=j) (by simp) (hf.mul (hg i)) hg h 0 (by simp)
  · intro h
    obtain ⟨i,T,hi,rfl,ht⟩ := peel (l:=2) h
    obtain ⟨j,U,hj,rfl,hu⟩ := peel (l:=1) ht
    obtain ⟨k,V,hk,rfl,_⟩ := peel (l:=0) hu
    have a := qMark_first μ _ hi hf hg bd
    have b := qMark_first μ _ hj (hf.mul (hg i)) hg a
    have d := qMark_first μ _ hk ((hf.mul (hg i)).mul (hg j)) hg b
    simp only [qMark,Pi.zero_apply,add_zero,mul_zero,sum_const_zero,sub_zero] at d
    simpa only [prod_insert hi,prod_insert hj,prod_insert hk,mul_assoc,one_pow,div_one] using
      MarkLF.extract (((hf.mul (hg i)).mul (hg j)).mul (hg k)) hg zero_lt_one V d

theorem qMark_bound (S : Finset ι) (bd : ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ 1) →
      ‖qMark S c L Q z‖ ≤ B) :
    (S = ∅ → ‖c‖ ≤ B) ∧
    (∀ i, S = {i} → ‖L i‖ ≤ B) ∧
    (∀ i j, S = {i,j} → i ≠ j → ‖Q i j + Q j i‖ ≤ B) := by
  have h := qMark_extract (c:=c) (L:=L) (Q:=Q) (B:=B) (Measure.dirac ()) S
    (Bdd.const 0) (fun _ => Bdd.const 0) (by simpa using bd)
  simpa only [zero_mul,integral_zero,zero_sub,norm_neg] using And.intro h.1 (And.intro h.2.1 h.2.2.1)

end HD44.Six.Counts.SparseRank.Pop
