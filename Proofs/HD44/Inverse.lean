import HD44.Secant
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Winner
open GaussianPair
variable [NeZero n] [NeZero p] {x : Rows n p} {q : ℝ}

def central (η t : ℝ) := η/4 ≤ t ∧ t ≤ 1-η/4

def inverse (x : Rows n p) (a : ℝ) := sInf {s | a ≤ cubeRank x s}

theorem Gate.order (h : Gate x q η T) (lo : η/4 ≤ cubeRank x s)
    (hi : cubeRank x t ≤ 1-η/4) (le : cubeRank x s ≤ cubeRank x t) : s ≤ t := by
  by_contra! ts
  have g := h.secant ts.le (lo.trans le) (le.trans hi)
  have l := mul_nonpos_of_nonneg_of_nonpos (inv_pos h.ep h.tp).le (sub_nonpos.mpr le)
  exact (not_le.mpr (mul_pos h.qp (sub_pos.mpr ts))) (g.trans l)

theorem Gate.at_level (h : Gate x q η T) (ca : central η a) :
    cubeRank x (inverse x a) = a := by
  obtain ⟨s,hs⟩ := h.root ca.1 ca.2
  have eq : inverse x a = s := by
    have inf : IsLeast {t | a ≤ cubeRank x t} s := by
      refine ⟨hs.ge,?_⟩
      intro t ht
      by_contra! ts
      have low : a ≤ cubeRank x t := ht
      exact (not_le.mpr ts) (h.order (ca.1.trans_eq hs.symm)
        ((cube_mono x h.safeX ts.le).trans (hs.le.trans ca.2)) (hs.le.trans low))
    exact inf.csInf_eq
  rw [eq,hs]

theorem Gate.compare (h : Gate x q η T) (ca : central η a) :
    cubeRank x s ≤ a ↔ s ≤ inverse x a := by
  have e := h.at_level ca
  refine ⟨fun r => ?_,fun l => (cube_mono x h.safeX l).trans_eq e⟩
  rcases le_total s (inverse x a) with le|le
  · exact le
  exact h.order (ca.1.trans (e.ge.trans (cube_mono x h.safeX le))) (e.le.trans ca.2)
    (r.trans e.ge)

theorem Gate.lipschitz (h : Gate x q η T) (ca : central η a) (cb : central η b) :
    q * |inverse x a-inverse x b| ≤ inverseCost η T * |a-b| := by
  have r (u v : ℝ) (cu : central η u) (cv : central η v) (uv : u ≤ v) :
      q*(inverse x v-inverse x u) ≤ inverseCost η T*(v-u) := by
    have eu := h.at_level cu
    have ev := h.at_level cv
    have f := (h.compare cv).mp (eu.le.trans uv)
    have z := h.secant f (cu.1.trans eu.ge) (ev.le.trans cv.2)
    rwa [eu,ev] at z
  rw [←abs_of_pos h.qp,←abs_mul,abs_le]
  have u := (inv_pos h.ep h.tp).le
  rcases le_total a b with l|l
  · have e := (h.compare cb).mp ((h.at_level ca).le.trans l)
    rw [abs_of_nonpos (sub_nonpos.mpr l)]
    constructor <;> linarith only [r a b ca cb l,
      mul_le_mul_of_nonneg_left e h.qp.le,mul_le_mul_of_nonneg_left l u]
  have e := (h.compare ca).mp ((h.at_level cb).le.trans l)
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  constructor <;> linarith only [r b a cb ca l,
    mul_le_mul_of_nonneg_left e h.qp.le,mul_le_mul_of_nonneg_left l u]

theorem Gate.rank_iff (h : Gate x q η T) (ca : central η a) :
    rawRank x ≤ a ↔ ∀ j, |component x j| ≤ inverse x a := by
  rw [rawRank,h.compare ca,maximum,Finset.sup'_le_iff]
  simp [coordScore]

end Winner
end HD44.Six
