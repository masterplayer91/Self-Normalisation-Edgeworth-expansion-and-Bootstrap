/-
  Bundled row-quadratic widths: `RQ n` packages an index type with `ψ, φ`; closed under
  addition, nonnegative scaling, constants and finite weighted sums.
-/
import SelfNormalized.Section814DelRQ

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- A row-quadratic width with its index type. -/
structure RQ (n : ℕ) where
  ι : Type
  inst : Fintype ι
  ψ : Fin n → ℝ → ℝ
  φ : ι → Fin n → ℝ → ℝ

attribute [instance] RQ.inst

namespace RQ

def eval (F : RQ n) (w : Vec n) : ℝ := rqFull F.ψ F.φ w

def mk' {ι : Type} [Fintype ι] (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) : RQ n :=
  ⟨ι, inferInstance, ψ, φ⟩

theorem eval_mk' {ι : Type} [Fintype ι] (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) (w : Vec n) :
    (mk' ψ φ).eval w = rqFull ψ φ w := rfl

def add (F G : RQ n) : RQ n := mk' (fun i y => F.ψ i y + G.ψ i y) (Sum.elim F.φ G.φ)

theorem eval_add (F G : RQ n) (w : Vec n) : (F.add G).eval w = F.eval w + G.eval w :=
  (rqFull_add F.ψ G.ψ F.φ G.φ w).symm

def smul (c : ℝ) (F : RQ n) : RQ n :=
  mk' (fun i y => c * F.ψ i y) (fun k i y => Real.sqrt c * F.φ k i y)

theorem eval_smul {c : ℝ} (hc : 0 ≤ c) (F : RQ n) (w : Vec n) :
    (F.smul c).eval w = c * F.eval w := (rqFull_smul c hc F.ψ F.φ w).symm

def const (C : ℝ) : RQ n := mk' (fun _ _ => C / n) (fun (k : Empty) _ _ => (0 : ℝ))

theorem eval_const (hn : 0 < n) (C : ℝ) (w : Vec n) : (const C : RQ n).eval w = C :=
  rqFull_const hn C w

/-- Weighted finite sum of a family of widths sharing one index type. -/
def wsum {τ : Type} [Fintype τ] {ι : Type} [Fintype ι] (W : τ → ℝ) (ψ : τ → Fin n → ℝ → ℝ)
    (φ : τ → ι → Fin n → ℝ → ℝ) : RQ n :=
  mk' (fun i y => ∑ t, W t * ψ t i y) (fun (q : τ × ι) i y => Real.sqrt (W q.1) * φ q.1 q.2 i y)

theorem eval_wsum {τ : Type} [Fintype τ] {ι : Type} [Fintype ι] (W : τ → ℝ) (hW : ∀ t, 0 ≤ W t)
    (ψ : τ → Fin n → ℝ → ℝ) (φ : τ → ι → Fin n → ℝ → ℝ) (w : Vec n) :
    (wsum W ψ φ).eval w = ∑ t, W t * rqFull (ψ t) (φ t) w :=
  (rqFull_wsum W hW ψ φ w).symm

/-- Good: measurable, nonnegative and square-integrable rows. -/
structure Good (ν : ProbabilityMeasure ℝ) (F : RQ n) : Prop where
  ψm : ∀ i, Measurable (F.ψ i)
  φm : ∀ k i, Measurable (F.φ k i)
  ψ0 : ∀ i y, 0 ≤ F.ψ i y
  ψi : ∀ i, Integrable (F.ψ i) (ν : Measure ℝ)
  φi : ∀ k i, Integrable (F.φ k i) (ν : Measure ℝ)
  φ2 : ∀ k i, Integrable (fun y => F.φ k i y ^ 2) (ν : Measure ℝ)

theorem Good.add {ν : ProbabilityMeasure ℝ} {F G : RQ n} (hF : F.Good ν) (hG : G.Good ν) :
    (F.add G).Good ν where
  ψm i := (hF.ψm i).add (hG.ψm i)
  φm k i := by rcases k with k | k; exacts [hF.φm k i, hG.φm k i]
  ψ0 i y := add_nonneg (hF.ψ0 i y) (hG.ψ0 i y)
  ψi i := (hF.ψi i).add (hG.ψi i)
  φi k i := by rcases k with k | k; exacts [hF.φi k i, hG.φi k i]
  φ2 k i := by rcases k with k | k; exacts [hF.φ2 k i, hG.φ2 k i]

theorem Good.smul {ν : ProbabilityMeasure ℝ} {F : RQ n} (hF : F.Good ν) {c : ℝ} (hc : 0 ≤ c) :
    (F.smul c).Good ν where
  ψm i := (hF.ψm i).const_mul c
  φm k i := (hF.φm k i).const_mul _
  ψ0 i y := mul_nonneg hc (hF.ψ0 i y)
  ψi i := (hF.ψi i).const_mul c
  φi k i := (hF.φi k i).const_mul _
  φ2 k i := by
    show Integrable (fun y => (Real.sqrt c * F.φ k i y) ^ 2) _
    simp only [mul_pow]
    exact (hF.φ2 k i).const_mul _

theorem good_const (ν : ProbabilityMeasure ℝ) {C : ℝ} (hC : 0 ≤ C) : (const C : RQ n).Good ν where
  ψm i := measurable_const
  φm k := k.elim
  ψ0 i y := div_nonneg hC (Nat.cast_nonneg n)
  ψi i := integrable_const _
  φi k := k.elim
  φ2 k := k.elim

end RQ

end Section811
end OrdinaryWildThreeHalves
