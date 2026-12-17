import Wild45.Start
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 230000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset
namespace Origin
theorem average_tends (f : ∀ n,Fin n → ℝ)
    (fp : ∀ n i, 0 ≤ f n i) (h : Tendsto (fun p => f p.n p.i) large (𝓝 0)) :
    Tendsto (fun n => (∑ i,f n i)/(n:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (div_nonneg
      (sum_nonneg fun i _ => fp n i) (Nat.cast_nonneg _))
  · intro a ha
    have b := eventually_comap.mp (h.eventually (gt_mem_nhds (half_pos ha)))
    filter_upwards [b,eventually_gt_atTop 0] with n hn np
    have r := sum_le_card_nsmul univ (f n) (a/2) (fun i _ => (hn ⟨n,i⟩ rfl).le)
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at r
    apply lt_of_le_of_lt _ (half_lt_self ha)
    exact (div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast np)).mpr r

theorem rare (u : ℝ) (E : ∀ n,Set (Rows n 1))
    (e : ∀ᶠ p in Design.near u, p.X ∉ E p.n) :
    Tendsto (fun n => avg u (E n)) atTop (𝓝 0) := by
  have p := (fit gaussian_iso u).eventually e
  have r := chance_bad (μ:=draws gaussianP Index.n) (l:=large)
    (P:=fun z => (data u z.1 z.2).X ∉ E (data u z.1 z.2).n) p
  simp only [not_not,data] at r
  exact average_tends (fun n => signedMass (amplitude u n) (E n))
    (fun _ _ => measureReal_nonneg) r

theorem bad_tends (R : Rule) (η a u : ℝ)
    (h : Tendsto (fun p => critical R η a p.X) (Design.near u) (𝓝 (limitCritical R η u a)))
    (δ : ℝ) (dp : 0 < δ) : Tendsto (badCut R η a u δ) atTop (𝓝 0) := by
  refine rare u (fun n => {x : Rows n 1 | δ < |critical R η a x - limitCritical R η u a|}) ?_
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ dp)] with p hp
  rw [Real.dist_eq] at hp
  exact not_lt.mpr hp.le
end Origin

end Wild45
