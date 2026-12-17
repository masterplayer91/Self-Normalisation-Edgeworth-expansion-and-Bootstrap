import HD44.SparseCube
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

open Winner (Gate central inverse inverseCost inv_pos)

def padded (η a : ℝ) := η/2 ≤ a ∧ a ≤ 1-η/2

theorem padded.central (ep : 0 < η) (pa : padded η a) : Winner.central η a :=
  ⟨by linarith [pa.1],by linarith [pa.2]⟩

theorem central_shift (ac : a ∈ Set.Icc η (1-η)) (ht : |t-a| ≤ η/2) : padded η t := by
  rcases abs_le.mp ht with ⟨l,u⟩
  exact ⟨by linarith [ac.1],by linarith [ac.2]⟩

/-- A sparse root need not be unique. All choices have the same error guarantee. -/
def IsRoot (Y : Rows n p) (q a s : ℝ) : Prop := q ≤ s ∧ sparse Y s = a
def root (Y : Rows n p) (q a : ℝ) :=
  if h : ∃ s, IsRoot Y q a s then Classical.choose h else q

structure Control (Y : Rows n p) (q η T d : ℝ) : Prop where
  gate : Gate Y q η T
  size : d ≤ η/4
  bound : ∀ s, q ≤ s → |cubeRank Y s - sparse Y s| ≤ d

theorem Control.exists_root (h : Control Y q η T δ) (pa : padded η a) :
    ∃ s, IsRoot Y q a s := by
  have ep := h.gate.ep
  have le := h.size
  obtain ⟨s,hs⟩ := h.gate.root (a:=1-η/4) (by linarith [pa.1,pa.2]) le_rfl
  have qs := h.gate.start (t:=s) (by linarith [pa.1,pa.2])
  have l : sparse Y q ≤ a := by linarith only [(abs_le.mp (h.bound q le_rfl)).1,
    h.gate.low,pa.1,ep,le]
  have r : a ≤ sparse Y s := by linarith only [(abs_le.mp (h.bound s qs.le)).2,hs,pa.2,le]
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc qs.le (sparse_cont h.gate.safeX).continuousOn
    (show a ∈ Set.Icc (sparse Y q) (sparse Y s) from ⟨l,r⟩)
  exact ⟨v,hv.1,he⟩

theorem Control.root_spec (h : Control Y q η T δ) (pa : padded η a) :
    IsRoot Y q a (root Y q a) := by
  rw [root,dif_pos (h.exists_root pa)]
  exact Classical.choose_spec (h.exists_root pa)

theorem Control.any_error (h : Control Y q η T δ) (pa : padded η a)
    (hs : IsRoot Y q a s) :
    q * |inverse Y a - s| ≤ inverseCost η T * δ := by
  have e := h.bound s hs.1
  rw [hs.2] at e
  have cs : central η (cubeRank Y s) :=
    ⟨by linarith only [(abs_le.mp e).1,pa.1,h.size],
     by linarith only [(abs_le.mp e).2,pa.2,h.size]⟩
  have eq : inverse Y (cubeRank Y s) = s := by
    have f := h.gate.at_level cs
    exact le_antisymm (h.gate.order (cs.1.trans_eq f.symm) cs.2 f.le)
      ((h.gate.compare cs).mp le_rfl)
  have z := h.gate.lipschitz (pa.central h.gate.ep) cs
  rw [eq,abs_sub_comm a] at z
  exact z.trans (mul_le_mul_of_nonneg_left e (inv_pos h.gate.ep h.gate.tp).le)

theorem Control.root_error (h : Control Y q η T δ) (pa : padded η a) :
    q * |inverse Y a - root Y q a| ≤ inverseCost η T * δ :=
  h.any_error pa (h.root_spec pa)

theorem control (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (cl : closeGram P M 4 Y) (r : Regime n p M κ)
    (sm : fee M K T κ * goalRate n p ≤ η/4) :
    Control Y q η T (fee M K T κ * goalRate n p) :=
  ⟨⟨r.valid law.std cl,ep,loc.sp,zero_lt_one.trans_le loc.Ap,
    lo _ (r.valid law.std cl) cl,loc.price⟩,sm,fun _ => sparse_error mn kp ku law loc cl r⟩

def window (η M K T κ : ℝ) :=
  min (threshold M κ) ((η/4)/(fee M K T κ + 1))

theorem window_pos (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (K T : ℝ) :
    0 < window η M K T κ := by
  have := fee_nn (M:=M) (K:=K) (T:=T) kp
  exact lt_min (threshold_pos mn κ) (by positivity)

theorem window_small (kp : 0 < κ) (r : goalRate n p < window η M K T κ) :
    fee M K T κ * goalRate n p ≤ η/4 := by
  have := fee_nn (M:=M) (K:=K) (T:=T) kp
  have b := (lt_div_iff₀ (by positivity : 0 < fee M K T κ + 1)).mp (lt_min_iff.mp r).2
  linarith only [b,goal_pos (n:=n) (p:=p)]

theorem uniform_control (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (r : goalRate n p < window η M K T κ) (cl : closeGram P M 4 Y) :
    Control Y q η T (fee M K T κ * goalRate n p) :=
  control mn ep kp ku law loc lo cl (regime mn kp (lt_min_iff.mp r).1) (window_small kp r)

end SparseRank
end Counts
end HD44.Six
