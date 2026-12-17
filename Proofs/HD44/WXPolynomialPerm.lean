import HD44.WXGaussianDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}

namespace WavePoly
variable {r : ℂ} {a : Fin n → ℂ} {z : TrialPoly.Term p → ℂ}


theorem zero_long {l : List (Fin n → ℂ)} (hl : 3 ≤ l.length) :
    symbolValue r a l = 0 := by
  match l with
  | [] => simp at hl
  | [_] => simp at hl
  | [_,_] => simp at hl
  | _ :: _ :: _ :: _ => simp [symbolValue]

/-- The ordering of the marked coordinates in the finite enumeration
does not affect the scalar or either polarized term. -/
theorem perm {l m : List (Fin n → ℂ)} (e : l.Perm m) :
    symbolValue r a l = symbolValue r a m := by
  induction e with
  | nil => rfl
  | @cons x l m h _ =>
    match l with
    | [] =>
      have z : m = [] := by simpa using h.symm
      rw [z]
    | [y] =>
      have z : m = [y] := by simpa using h.symm
      rw [z]
    | u :: v :: w =>
      rw [zero_long (by simp),zero_long (by simp [← h.length_eq])]
  | swap x y l =>
    match l with
    | [] => exact symbol2_symm r a y x
    | _ :: _ => simp [symbolValue]
  | trans _ _ e₁ e₂ => exact e₁.trans e₂

theorem mark_equiv (Y : Rows n p) (j : ι → Coord p) (e : Fin k ≃ ι) :
    symbolValue r a (markList Y j) =
      symbolValue r a (List.ofFn fun i => quadMark Y (j (e i))) := by
  have h : k = Fintype.card ι := by simpa using Fintype.card_congr e
  subst k
  have p := Equiv.Perm.ofFn_comp_perm (e.trans (Fintype.equivFin ι))
    (fun i => quadMark Y (j ((Fintype.equivFin ι).symm i)))
  apply perm
  simpa [markList,Function.comp_def] using p.symm

theorem slots_one (b : TrialPoly.Term p) :
    Fintype.card (MarkLF.wordSlots faceDegree (fun _ : Fin 1 => b)) = faceDegree b := by
  simp [MarkLF.wordSlots,Fintype.card_sigma]

theorem slots_two (b c : TrialPoly.Term p) :
    Fintype.card (MarkLF.wordSlots faceDegree ![b,c]) = faceDegree b + faceDegree c := by
  simp [MarkLF.wordSlots,Fintype.card_sigma,Fin.sum_univ_two]

def oneSlot (b : TrialPoly.Term p) :
    Fin (faceDegree b) ≃ MarkLF.wordSlots faceDegree (fun _ : Fin 1 => b) :=
  Equiv.ofBijective (fun i => ⟨0,i⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j h => by simpa using h,by rw [Fintype.card_fin,slots_one]⟩)

def twoSlots (b c : Fin 1 → Coord p) :
    Fin 2 ≃ MarkLF.wordSlots faceDegree ![.inl b,.inl c] :=
  Equiv.ofBijective ![⟨0,(0:Fin 1)⟩,⟨1,(0:Fin 1)⟩] (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_fin,slots_two];rfl⟩
    intro i j h
    have e := congrArg Sigma.fst h
    fin_cases i <;> fin_cases j <;> simp at e ⊢)

end WavePoly
end HD44.Six.Counts.SparseRank.Tiles
