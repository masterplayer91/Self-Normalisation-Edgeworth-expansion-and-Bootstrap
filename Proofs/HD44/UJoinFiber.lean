import HD44.UJoinAverage
import HD44.UBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (On dir_l1_general)
open Counts.SparseRank (order)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m h : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {G L A B B₀ J R S M t u : ℝ} {E : Set (Vec p)} {I : Finset (Fin p)}
variable {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}
variable {s r₀ z θ : Vec p}

namespace Join

lemma section_base (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (R : ℝ) (h : ℕ) (Y : Rows m p) :
    sectionSet (h:=h) (fullBase n F V R (h+m)) Y =
      fullBase n F (after n F V Y) R h := by
  ext X
  simp only [sectionSet,Set.mem_preimage,fullBase,Set.mem_setOf_eq,append_after]

/-- Frozen outer rows contribute only a unit-modulus phase, and shift the
constant in each cubic slot. This identity works also if h = n. -/
lemma average_transfer {N : ℕ} {C K : ℝ} (hn : h ≤ N)
    (rn : 0 ≤ R) (jp : 0 < J) (ln : 0 ≤ L)
    (norm : ∀ j,(F j).Normalized n P A)
    (hd : On r₀ I) (tr : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (Q : RowLaw p)
    (inner : ∀ U : ∀ j, Fin (F j).count → ℝ,
      ‖∫ X in fullBase n F U R h, blockWave n F U s r₀ z t X ∂sample Q h‖ ≤
        C + K * (sample Q h).real (fullBase n F U R h)ᶜ) :
    ‖∫ X in fullBase n F V R N, blockWave n F V s r₀ z t X ∂sample Q N‖ ≤
      C + K * (sample Q N).real (fullBase n F V R N)ᶜ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine append_average (h:=h) (m:=m) Q (fullBase_meas n F V R (h+m))
    (block_meas n F V s r₀ z t (h+m)) (A:=envelope A R J L I.card)
    (exp_pos _).le (fun X hx => chart_bound rn jp ln norm hd tr hx s z t) ?_
  intro Y
  rw [section_base]
  simp_rw [append_wave]
  rw [integral_const_mul,norm_mul,wave_norm,one_mul]
  exact inner _

end Join

end HD44.Six.Osc.Retain
