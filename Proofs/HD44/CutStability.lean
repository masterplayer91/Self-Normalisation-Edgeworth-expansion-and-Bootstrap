import HD44.FlagCut
import HD44.ProbeGram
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

set_option linter.unusedSectionVars false

theorem cut_above (qp : 0 < q) (st : q < s) (h : a < sparse Y s) :
    cut n Y q a < s :=
  ((strict_crossing Y qp s a).mp ⟨st,by rwa [max_eq_right st.le]⟩).2

theorem cut_below (qp : 0 < q) (qs : q < s) (lo : sparse Y s < a)
    (qt : q < t) (hi : a < sparse Y t) : s ≤ cut n Y q a := by
  have ex := ((strict_crossing Y qp t a).mp ⟨qt,by rwa [max_eq_right qt.le]⟩).1
  exact le_of_not_gt fun h => (not_lt.mpr lo.le) (by
    simpa only [max_eq_right qs.le] using ((strict_crossing Y qp s a).mpr ⟨ex,h⟩).2)

theorem Control.q_lt_cut (ctrl : Control Y q η T δ) (pa : padded η a) :
    q < cut n Y q a := by
  obtain ⟨l,e⟩ := ctrl.cut_spec pa
  exact ctrl.gate.start (by
    linarith only [ctrl.size,pa.1,e,(abs_le.mp (ctrl.bound _ l)).1])

theorem Control.before (ctrl : Control Y q η T δ) (pa : padded η a)
    (qs : q ≤ s) (h : s < cut n Y q a) : sparse Y s < a := by
  have e := ctrl.cut_spec pa
  exact lt_of_le_of_ne ((sparse_mono ctrl.gate.safeX h.le).trans e.2.le)
    (fun he => h.ne (ctrl.unique pa ⟨qs,he⟩))

/-- Joint continuity at a regular array. The approaching arrays are
unrestricted. In particular they do not need full column rank. -/
theorem Control.joint_continuity (ctrl : Control Y q η T δ) (pa : padded η a) :
    ContinuousAt (fun v : Rows n p × ℝ => cut n v.1 q v.2) (Y,a) := by
  have qc := ctrl.q_lt_cut pa
  have qp := ctrl.gate.qp
  have c (s : ℝ) : ContinuousAt (fun v : Rows n p × ℝ => sparse v.1 s) (Y,a) :=
    by
      have h := (cdf_at ctrl.gate.safeX s n).comp (x:=(Y,a))
        (show ContinuousAt (fun v : Rows n p × ℝ => v.1) (Y,a) from continuousAt_fst)
      exact h
  have up (t) (ct : cut n Y q a < t) :
      ∀ᶠ v : Rows n p × ℝ in 𝓝 (Y,a), v.2 < sparse v.1 t :=
    Filter.Tendsto.eventually_lt continuousAt_snd (c t) ((ctrl.cut_lt pa (qc.trans ct).le).mp ct)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨s,hs,sc⟩ := exists_between (max_lt hl qc)
    obtain ⟨ls,qs⟩ := max_lt_iff.mp hs
    obtain ⟨t,ct⟩ := exists_gt (cut n Y q a)
    have lo : ∀ᶠ v : Rows n p × ℝ in 𝓝 (Y,a), sparse v.1 s < v.2 :=
      Filter.Tendsto.eventually_lt (c s) continuousAt_snd (ctrl.before pa qs.le sc)
    filter_upwards [lo,up t ct] with v h1 h2
    exact ls.trans_le (cut_below qp qs h1 (qc.trans ct) h2)
  intro t ct
  filter_upwards [up t ct] with v h
  exact cut_above qp (qc.trans ct) h

theorem Control.perturbation {W : Rows n p} (ctrl : Control Y q η T δ)
    (pa : padded η a) (level : padded η (sparse Y (cut n W q a)))
    (same : sparse W (cut n W q a) = a) (qc : q ≤ cut n W q a) :
    q*|cut n W q a - cut n Y q a| ≤ Winner.inverseCost η T *
      |sparse Y (cut n W q a) - sparse W (cut n W q a)| := by
  have d := ctrl.lipschitz pa level
  have e := ctrl.unique level (s:=cut n W q a) ⟨qc,rfl⟩
  rw [←e] at d
  rwa [same]

theorem Control.local_perturbation (ctrl : Control Y q η T δ) (ac : a ∈ Set.Icc η (1-η)) :
    ∀ᶠ W in 𝓝 Y, q*|cut n W q a - cut n Y q a| ≤ Winner.inverseCost η T *
      |sparse Y (cut n W q a) - sparse W (cut n W q a)| := by
  have pa := central_shift (t:=a) ac (by simpa using (half_pos ctrl.gate.ep).le)
  have cv : ContinuousAt (fun W : Rows n p => cut n W q a) Y :=
    by
      have j : ContinuousAt (fun W : Rows n p => (W,a)) Y :=
        (continuous_id.prodMk continuous_const).continuousAt
      have h := (ctrl.joint_continuity pa).comp (f:=fun W : Rows n p => (W,a)) (x:=Y) j
      exact h
  have c : ContinuousAt (fun W : Rows n p => |sparse Y (cut n W q a) - a|) Y :=
    (((sparse_cont ctrl.gate.safeX).continuousAt.comp cv).sub continuousAt_const).abs
  have le : |sparse Y (cut n Y q a) - a| < η/2 := by
    rw [(ctrl.cut_spec pa).2,sub_self,abs_zero];exact half_pos ctrl.gate.ep
  filter_upwards [c.eventually (gt_mem_nhds le),ctrl.stable pa,
    cv.eventually (lt_mem_nhds (ctrl.q_lt_cut pa))] with W h1 h2 h3
  exact ctrl.perturbation pa (central_shift ac (le_of_lt h1)) h2 (le_of_lt h3)

end SparseRank
end Counts
end HD44.Six
