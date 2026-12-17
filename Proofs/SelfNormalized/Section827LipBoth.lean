import SelfNormalized.Section827LipSpectral
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1800000
open scoped Topology ContDiff
variable {n m k p : ℕ}

/-- Enlarge a uniform spectral constant or an exponent for a nonzero sample size. -/
theorem spectralWeight.widen [NeZero n] {g:RankPlane p→ℂ} {a U V:ℝ}
    (h:spectralWeight volume a m n U g) (un:0≤U) (le:U≤V) (mk:m≤k) :
    spectralWeight volume a k n V g := by
  have l : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (NeZero.one_le:1≤n)
  exact ⟨h.1,h.2.1,h.2.2.1.trans (mul_le_mul le (pow_le_pow_right₀ l mk)
    (by positivity) (un.trans le)), h.2.2.2.trans le⟩

/-- Simultaneous control of the Fourier weights and their divided differences
with one common constant, uniform in the sample size and the family. -/
theorem spectral_jet_both (p:ℕ) {a L H:ℝ} {K:Set (ScatterSpace p)}
    (ap:0<a) (ln:0≤L) (hn:0≤H) (kc:IsCompact K) :
    ∃V:ℝ,0<V ∧ ∀ n:ℕ,∀[NeZero n],∀(f:(ℝ×ℝ)→ RankPlane p → ℂ) (S:Set (ℝ×ℝ)),
    Convex ℝ S →
    (∀u∈S, Measurable (f u) ∧ ∀z,z.2∉K → f u z=0) →
    (∀s:NumSpace p, ∀t∈K, ∀u∈S, let h:=fun y:ScatterSpace p × (ℝ×ℝ) => f y.2 (s,y.1)
      ContDiffAt ℝ (scatterOrder p+1:ℕ) h (t,u) ∧
        ∀ j:ℕ, j ≤ scatterOrder p+1 → ‖iteratedFDeriv ℝ j h (t,u)‖ ≤ L*(1+‖s‖)^j) →
    (∀u∈S,SmoothBand 4 (scatterOrder p) n H (f u)) →
    (∀u∈S,spectralWeight volume a (4*firstOrder p (scatterOrder p+1)) n V
      (scatterWeight 4 n (f u))) ∧
    (∀u∈S,∀v∈S,spectralWeight volume a (4*firstOrder p (scatterOrder p+1)) n
      (V*‖u-v‖) (fun z=>scatterWeight 4 n (f u) z - scatterWeight 4 n (f v) z)) := by
  obtain ⟨V,vp,wt⟩ := spectral_jet_lip p ap ln kc
  obtain ⟨U,up,bd⟩ := spectral_of_smoothBand p ap hn 4 (scatterOrder p)
  refine ⟨max U V,up.trans_le (le_max_left U V),?_⟩
  intro n _ f S cv supp jets smooth
  constructor
  · intro u hu
    exact (bd n _ (smooth u hu)).widen up.le (le_max_left U V) (by unfold firstOrder; omega)
  intro u hu v hv
  exact (wt f S cv supp jets u hu v hv n).widen (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right U V) (norm_nonneg _)) le_rfl

#print axioms spectral_jet_both

end SelfNormalized.TwoRunBounds
end
