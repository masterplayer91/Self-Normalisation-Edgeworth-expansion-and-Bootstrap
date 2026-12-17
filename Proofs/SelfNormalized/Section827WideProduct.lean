import SelfNormalized.Section827TaylorProfile
import SelfNormalized.Section826ChartReady
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalGaussian (spectrum normalize_matrix standardized)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
open scoped Topology ContDiff
variable {R S:Entries p} {κ U η D b ε:ℝ}

variable [NeZero p] {x:Rows n p} {C L:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}



theorem WidthControl.lower {K O:Set (ScatterSpace p)} {ψ:ScatterSpace p→NumSpace p}
    (h:WidthControl (m+1) D K O ψ χ):WidthControl m D K O ψ χ:=
  ⟨h.one,h.compact,h.opened,h.sub,h.zero,h.positive,h.cutoff.of_le (by exact_mod_cast Nat.le_succ m),
    fun i=>(h.width i).of_le (by exact_mod_cast Nat.le_succ m),
    fun x hx j hj=>h.cutBound x hx j (by omega),
    fun x hx i j hj=>h.widthBound x hx i j (by omega)⟩

theorem jetArea_abs (ep:0<η) (eu:η≤1/2) {v:ℝ×ℝ} (hv:v∈jetArea p η) : |v.2|≤1:=by
  have pp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  apply (abs_le.mpr hv.2).trans
  rw [div_le_iff₀ (by positivity:0<16*(p:ℝ))]
  linarith

theorem wide_product {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {O:Set E} {x:E}
    {ψ:E→NumSpace p} {χ:E→ℝ} (op:IsOpen O) (mem:x∈O) (one:1≤D)
    (co:ContDiffOn ℝ n χ O) (wi:∀i,ContDiffOn ℝ n (fun y=>ψ y i) O)
    (cb:∀ j:ℕ,j≤n→‖iteratedFDeriv ℝ j χ x‖≤D)
    (bounds:∀ i,∀ j:ℕ,j≤n→‖iteratedFDeriv ℝ j (fun y=>ψ y i) x‖≤D)
    (wb : ∀ s, ‖w s‖ ≤ 1) (s:NumSpace p):
    JetBound O x n (1+‖s‖) (movingCost p n D)
      (fun y=>(χ y:ℂ)*w s*∏i,segmentProfile (s i) (ψ y i)):=by
  have dn := zero_le_one.trans one
  have wa : 1 ≤ 1+‖s‖ := le_add_of_nonneg_right (norm_nonneg _)
  have ch : JetBound O x n (1+‖s‖) D (fun y => (χ y : ℂ)) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn co, ?_⟩
    intro j hj
    have t := co.contDiffAt (op.mem_nhds mem)
    refine le_trans (Complex.ofRealLI.norm_iteratedFDeriv_comp_left t
      (i:=j) (by exact_mod_cast hj)).le ?_
    exact (cb j hj).trans (le_mul_of_one_le_right dn (one_le_pow₀ wa))
  have l := ch.mul (JetBound.const wa (wb s)) op mem wa dn zero_le_one
  have b (i) : JetBound O x n (1+‖s‖) (segmentCost n D)
      (fun y => segmentProfile (s i) (ψ y i)) :=
    segment_jet op mem one
      (by rw [← Real.norm_eq_abs]; exact add_le_add le_rfl (norm_le_pi_norm s i))
      (wi i) (bounds i)
  have bn : 0 ≤ segmentCost n D := by unfold segmentCost; positivity
  have r := jetBound_prod op mem wa bn Finset.univ _ b
  have q := l.mul r op mem wa (by positivity) (by positivity)
  simpa only [Finset.card_univ, movingCost] using q


end SelfNormalized.TwoRunBounds
end
