import Wild45.Identify
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

def localQ (f : ℝ → ℝ → ℝ) (a u : ℝ) := sInf {y | a ≤ f u y}

theorem local_root (f : ℝ → ℝ → ℝ) (c : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (m : ∀ u, StrictMono (f u)) {t a : ℝ} (e : f 0 t = a) :
    Tendsto (localQ f a) (𝓝 0) (𝓝 t) ∧
    ∀ᶠ u in 𝓝 0, f u (localQ f a u) = a := by
  have near (ε : ℝ) (ep : 0 < ε) :
      ∀ᶠ u in 𝓝 0, dist (localQ f a u) t < ε ∧ f u (localQ f a u) = a := by
    have s (b : ℝ) : Tendsto (fun u => f u b) (𝓝 0) (𝓝 (f 0 b)) :=
      (c.comp (continuous_id.prodMk continuous_const)).tendsto 0
    have l := (m 0 (show t-ε < t by linarith)).trans_eq e
    have r := e.symm.trans_lt (m 0 (show t < t+ε by linarith))
    filter_upwards [(s _).eventually (gt_mem_nhds l),(s _).eventually (lt_mem_nhds r)]
      with u hl hr
    have cu : Continuous (f u) := c.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc (show t-ε ≤ t+ε by linarith) cu.continuousOn
      (show a ∈ Set.Icc (f u (t-ε)) (f u (t+ε)) from ⟨hl.le,hr.le⟩)
    rw [localQ,solve (m u) hy,Real.dist_eq,abs_lt]
    have p := (m u).lt_iff_lt.mp (hl.trans_eq hy.symm)
    have q := (m u).lt_iff_lt.mp (hy.trans_lt hr)
    exact ⟨⟨by linarith,by linarith⟩,hy⟩
  exact ⟨Metric.tendsto_nhds.mpr fun ε ep => (near ε ep).mono fun _ h => h.1,
    (near 1 zero_lt_one).mono fun _ h => h.2⟩

theorem fourth_limit {f R : ℝ → ℝ} {a l d : ℝ}
    (lim : Tendsto R (𝓝 0) (𝓝 d))
    (ex : ∀ᶠ u in 𝓝 0, f u = a + l*u + R u*u^4) :
    Tendsto (fun x : ℝ => ((f x + f (-x))/2-a)/x^4) (𝓝[>] 0) (𝓝 d) := by
  have ng : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have s := ((lim.add (lim.comp ng)).div_const 2).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  rw [show (d+d)/2 = d by ring] at s
  refine s.congr' ?_
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [pos, ex.filter_mono nhdsWithin_le_nhds,
    (ng.eventually ex).filter_mono nhdsWithin_le_nhds] with x xp h j
  simp only [Function.comp_apply,h,j]
  field_simp;ring

end Wild45
