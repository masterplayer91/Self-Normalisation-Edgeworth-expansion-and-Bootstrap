import SelfNormalized.Section833Lead
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


/-- Same infima and fallback as cutoff and calibratedLevel of the manuscript.
F is the first fitted CDF. O is the outer coverage curve. -/
def doubleEvent (F O : ℝ → ℝ) (η a S : ℝ) : Prop := by
  classical
  let A := {b ∈ Set.Icc (η/2) (1-η/2) | a ≤ O b}
  let β := if A.Nonempty then sInf A else 1-η/2
  exact S ≤ sInf {t | β ≤ F t}

structure Window (F O : ℝ → ℝ) (η a S b f V s δ e : ℝ) : Prop where
  first : Monotone F
  outer : MonotoneOn O (Set.Icc (η/2) (1-η/2))
  slope : 0 < f
  lo : η/2 ≤ b-δ
  hi : b+δ ≤ 1-η/2
  pos : 0 ≤ δ
  below : O (b-δ) < a
  above : a ≤ O (b+δ)
  lower : F (S+s-V-(δ+e)/f) < b-δ
  upper : b+δ ≤ F (S+s-V+(δ+e)/f)

theorem Window.sandwich {F O : ℝ → ℝ} {η a S b f V s δ e : ℝ}
    (w : Window F O η a S b f V s δ e) :
    (f*(V-s) < -(δ+e) → doubleEvent F O η a S) ∧
    (δ+e < f*(V-s) → ¬doubleEvent F O η a S) := by
  classical
  let A := {y ∈ Set.Icc (η/2) (1-η/2) | a ≤ O y}
  have adm : b+δ ∈ A := ⟨⟨by linarith [w.lo,w.pos],w.hi⟩,w.above⟩
  have ne : A.Nonempty := ⟨_,adm⟩
  have bd : BddBelow A := ⟨η/2,fun _ h => h.1.1⟩
  have hi : sInf A ≤ b+δ := csInf_le bd adm
  have lo : b-δ ≤ sInf A := by
    apply le_csInf ne
    intro y hy
    by_contra! t
    have q := w.outer hy.1 (show b-δ ∈ Set.Icc (η/2) (1-η/2) from
      ⟨w.lo,by linarith [w.hi,w.pos]⟩) t.le
    exact (not_lt.mpr (hy.2.trans q)) w.below
  let T := {t | sInf A ≤ F t}
  have mem : S+s-V+(δ+e)/f ∈ T := hi.trans w.upper
  have te : T.Nonempty := ⟨_,mem⟩
  have lb : ∀ y ∈ T, S+s-V-(δ+e)/f ≤ y := by
    intro y hy
    have m : sInf A ≤ F y := hy
    exact le_of_not_gt (fun z => (not_lt.mpr (lo.trans (m.trans (w.first z.le)))) w.lower)
  have tb : BddBelow T := ⟨_,lb⟩
  have eq : doubleEvent F O η a S ↔ S ≤ sInf T := by
    unfold doubleEvent
    change (S ≤ sInf {t | (if A.Nonempty then sInf A else 1-η/2) ≤ F t}) ↔ _
    rw [if_pos ne]
  constructor
  · intro h
    have a1 : (δ+e)/f < s-V := (div_lt_iff₀ w.slope).mpr (by linarith only [h])
    exact eq.mpr ((show S ≤ S+s-V-(δ+e)/f by linarith only [a1]).trans (le_csInf te lb))
  · intro h u
    have a1 : (δ+e)/f < V-s := (div_lt_iff₀ w.slope).mpr (by linarith only [h])
    have j := (eq.mp u).trans (csInf_le tb mem)
    linarith only [j,a1]
#print axioms Window.sandwich

end OrdinaryWildThreeHalves.Calibration
