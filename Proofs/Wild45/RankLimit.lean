import Wild45.Quant
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

namespace Design
theorem abs_nn (x : Rows n 1) : 0 ≤ maximum .absolute x := by
  have un : (Finset.univ : Finset (Fin 1)) = {0} := by ext j; simp [Subsingleton.elim j 0]
  simp only [maximum,un,Finset.sup'_singleton,coordScore]
  exact abs_nonneg _

theorem rank_cdf (ν : ProbabilityMeasure ℝ) (p : Design) (tp : 0 < t) :
    rankCDF ν p.X (base .absolute t) = rawCDF ν .absolute p t := by
  rw [baseG t tp]
  unfold rankCDF rawCDF
  congr 1
  ext w
  exact G_strict.le_iff_le (abs_nn _) tp.le

theorem rank_limit (m : Weight ν) (u : ℝ) (tp : 0 < t) :
    Tendsto (fun p => rankCut ν p.X (base .absolute t)) (near u)
      (𝓝 (rankLimitCut ν u (base .absolute t))) := by
  rw [rank_cut_eq m u tp]
  refine bracket_limit (t:=Q .absolute ν u t) _ (fun p y => rankCDF ν p.X (base .absolute y))
    (fun _ => base .absolute t) (C .absolute ν u) (base .absolute) (base_cont .absolute)
    (Cmono .absolute m u) (by rw [C_Q .absolute m];exact tendsto_const_nhds) ?_
  filter_upwards [lt_mem_nhds (Qpos m u (baseG_pos tp))] with y hy
  constructor
  · simp_rw [rank_cdf ν _ hy]
    exact raw_limit .absolute m u (fun _ => hy)
  · apply Eventually.of_forall;intro z p h1 h2
    have mono : Monotone (rankCDF ν p.X) :=
      fun _ _ h => measureReal_mono (fun _ hw => le_trans hw h)
    exact inf_bracket mono h1 h2

theorem two_limit {ν₁ ν₂ : ProbabilityMeasure ℝ} (m₁ : Weight ν₁) (m₂ : Weight ν₂)
    (η u : ℝ) (hp : 0 < a) (hu : a < 1) :
    Tendsto (fun p => critical (.twoRun ν₁ ν₂) η a p.X) (near u)
      (𝓝 (limitCritical (.twoRun ν₁ ν₂) η u a)) := by
  obtain ⟨t,rfl⟩ := base_attain .absolute hp hu
  have tp := (base_mono .absolute).lt_iff_lt.mp (base_abs_zero.trans_lt hp)
  exact (((rank_limit m₁ u tp).const_mul 8).sub ((rank_limit m₂ u tp).const_mul 5)).div_const 3
end Design

end Wild45
