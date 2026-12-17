import Wild45.Fit0
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

theorem inv_cont (D : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (dc : Continuous (fun p : ℝ × ℝ => D p.1 p.2)) (bc : Continuous B)
    (dm : ∀ u, StrictMono (D u)) (eq : ∀ u t, D u (J u t) = B t) :
    Continuous (fun p : ℝ × ℝ => J p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨u,t⟩
  have l (b : ℝ) : Tendsto (fun p : ℝ × ℝ => D p.1 b) (𝓝 (u,t)) (𝓝 (D u b)) :=
    (dc.comp (continuous_fst.prodMk continuous_const)).tendsto (u,t)
  have r : Tendsto (fun p : ℝ × ℝ => B p.2) (𝓝 (u,t)) (𝓝 (B t)) :=
    (bc.comp continuous_snd).tendsto (u,t)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have s : D u b < B t := (dm u hb).trans_eq (eq u t)
    filter_upwards [(l b).eventually_lt r s] with p hp
    exact (dm p.1).lt_iff_lt.mp (hp.trans_eq (eq p.1 p.2).symm)
  · intro b hb
    have s : B t < D u b := (eq u t).symm.trans_lt (dm u hb)
    filter_upwards [r.eventually_lt (l b) s] with p hp
    exact (dm p.1).lt_iff_lt.mp ((eq p.1 p.2).trans_lt hp)
variable (T : Target)
theorem Qcont (m : Weight ν) : Continuous (fun p : ℝ × ℝ => Q T ν p.1 p.2) :=
  inv_cont (C T ν) (base T) (Q T ν) (Ccont T m) (base_cont T) (Cmono T m) (C_Q T m)

end Wild45
