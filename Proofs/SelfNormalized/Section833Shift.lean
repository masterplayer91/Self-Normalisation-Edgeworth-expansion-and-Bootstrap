import SelfNormalized.Section833Bias
import SelfNormalized.Section833Covariance
import Mathlib.Tactic.FieldSimp
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {Q C U : α → ℝ} [IsProbabilityMeasure μ]

def empirical (g : α → ℝ) (x : Fin n → α) := (∑ i, g (x i))/(n:ℝ)
def moved (μ : Measure α) (g : α → ℝ) (a : ℝ) (S : (Fin n → α) → ℝ) (x : Fin n → α) :=
  S x + a * empirical (center μ g) x
def law (μ : Measure α) (f : (Fin n → α) → ℝ) (s : ℝ) :=
  (Measure.pi (fun _ : Fin n => μ)).real {x | f x ≤ s}

theorem Model.replacement [NeZero n] (h : Model μ Q C U K) (d a : ℝ) :
    ∃ Δ : ℝ, |Δ| ≤ |a| * (d^2*K) ∧
    ∀ (S : (Fin n → α) → ℝ) (s : ℝ),
    |law μ (moved μ (original Q C d) a S) s -
      law μ (moved μ (approx Q C U d) a S) (s+Δ)| ≤ n*(d^4*K) := by
  let f := original Q C d
  let g := approx Q C U d
  let u := (∫ x, f x ∂μ) - ∫ x, g x ∂μ
  let E := bad n d U
  have hu : |u| ≤ d^2*K := (h.bias d).2
  refine ⟨a*u,by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _),?_⟩
  intro S s
  have shift (x : Fin n → α) (hx : x ∉ E) :
      moved μ g a S x = moved μ f a S x + a*u := by
    have eq (i) : center μ g (x i) = center μ f (x i)+u := by
      have cap : d^4 * U (x i) ≤ 1 := le_of_not_gt fun k => hx ⟨i,k⟩
      have same : g (x i) = f (x i) := by
        simp [g,f,approx,original,row,localC,if_pos cap]
      unfold center u
      rw [same]
      ring
    unfold moved empirical
    simp_rw [eq]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have np : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
    <;> ring
  let A := {x | moved μ f a S x ≤ s}
  let B := {x | moved μ g a S x ≤ s+a*u}
  have i : A ⊆ B ∪ E := by
    intro x hx
    by_cases y : x ∈ E
    · exact Or.inr y
    left
    exact (shift x y).le.trans (add_le_add_right (show moved μ f a S x ≤ s from hx) _)
  have j : B ⊆ A ∪ E := by
    intro x hx
    by_cases y : x ∈ E
    · exact Or.inr y
    left
    change moved μ g a S x ≤ s+a*u at hx
    rw [shift x y] at hx
    exact le_of_add_le_add_right hx
  let ν := Measure.pi (fun _ : Fin n => μ)
  have l := (measureReal_mono (μ:=ν) i).trans (measureReal_union_le ..)
  have r := (measureReal_mono (μ:=ν) j).trans (measureReal_union_le ..)
  have e : ν.real E ≤ n*(d^4*K) := h.bad_sample n d
  change |ν.real A - ν.real B| ≤ _
  exact abs_le.mpr ⟨by linarith only [r,e],by linarith only [l,e]⟩

theorem scaled [NeZero n] (dn : 0 ≤ D) :
    let δ := √(D/(n:ℝ))
    D*(δ^2*K) = K*(D^2/n) ∧ (n:ℝ)*(δ^4*K) = K*(D^2/n) := by
  intro δ
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : δ^2 = D/n := sq_sqrt (by positivity)
  rw [show δ^4=(δ^2)^2 from by ring,h]
  constructor <;> field_simp <;> ring

theorem Model.replacement_rate [NeZero n] (h : Model μ Q C U K) (dn : 0 ≤ D)
    (kn : 0 ≤ K) (a : ℝ) (size : |a| ≤ D) :
    let d := √(D/(n:ℝ))
    ∃ Δ : ℝ, |Δ| ≤ K*(D^2/n) ∧
    ∀ (S : (Fin n → α) → ℝ) (s : ℝ),
    |law μ (moved μ (original Q C d) a S) s -
      law μ (moved μ (approx Q C U d) a S) (s+Δ)| ≤ K*(D^2/n) := by
  intro d
  obtain ⟨Δ,hΔ,e⟩ := h.replacement (n:=n) d a
  obtain ⟨b,c⟩ := scaled (n:=n) (K:=K) dn
  exact ⟨Δ,hΔ.trans ((mul_le_mul_of_nonneg_right size (by positivity)).trans_eq b),
    fun S s => (e S s).trans_eq c⟩
#print axioms Model.replacement_rate

end OrdinaryWildThreeHalves.Calibration
