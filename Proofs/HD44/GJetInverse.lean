import HD44.GJetProduct
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
namespace Frame
variable (d : Frame ι E) (z : E) {f g : E → ℝ}

theorem cost_neg (hf : ContDiffAt ℝ ∞ f z) (k : ℕ) (b : Bool) :
    d.cost z k b (-f) = d.cost z k b f := by
  induction k generalizing f b with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost,cost,Pi.neg_apply,abs_neg]
    congr 1
    apply sum_congr rfl
    intro i _
    have a : along (d.axis i) (-f) =ᶠ[𝓝 z] -(along (d.axis i) f) := by
      filter_upwards [diff_near hf] with x h
      change fderiv ℝ (fun y => -f y) x (d.axis i) = _
      rw [h.hasFDerivAt.neg.fderiv]
      rfl
    rw [d.congr z _ _ a,d.congr z _ _ a,ih (smooth_along hf _),ih (smooth_along hf _)]

theorem along_recip (hf : ContDiffAt ℝ ∞ f z) (hn : f z ≠ 0) (v : E) :
    along v f⁻¹ =ᶠ[𝓝 z] -((f⁻¹ * f⁻¹) * along v f) := by
  have h : ContDiffAt ℝ ∞ f⁻¹ z := hf.inv hn
  have a : f*f⁻¹ =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hf.continuousAt.eventually_ne hn] with x nx
    exact mul_inv_cancel₀ nx
  filter_upwards [hf.continuousAt.eventually_ne hn,along_prod z hf h v,
    a.fderiv (𝕜:=ℝ)] with x nx hp hd
  rw [along,hd,fderiv_const_apply,ContinuousLinearMap.zero_apply] at hp
  simp only [Pi.mul_apply,Pi.add_apply,Pi.inv_apply] at hp
  simp only [Pi.neg_apply,Pi.mul_apply,Pi.inv_apply]
  field_simp at hp ⊢
  linarith only [hp]

theorem increase {l : ℕ} (h : k ≤ l) (b : Bool) (f : E → ℝ) : d.cost z k b f ≤ d.cost z l b f :=
  (monotone_nat_of_le_succ fun i => d.mono z i b f) h

def invMajor (a c : ℝ) : ℕ → ℝ
  | 0 => a
  | k+1 => a + ((3:ℝ)^k * ((3:ℝ)^k * invMajor a c k * invMajor a c k)) * c

theorem cost_inv (hf : ContDiffAt ℝ ∞ f z) (hn : f z ≠ 0)
    (ha : |(f z)⁻¹| ≤ A) (k : ℕ) (b : Bool) (hc : d.cost z k b f ≤ C) :
    d.cost z k b f⁻¹ ≤ invMajor A C k := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    have hp : 0 ≤ (3:ℝ)^k := by positivity
    have hh : ContDiffAt ℝ ∞ f⁻¹ z := hf.inv hn
    have h := ih ((d.mono z k b f).trans hc)
    have ha' := (d.pos z k b f⁻¹).trans h
    have ix := (d.cost_prod z hh hh k b).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h hp) h (d.pos z k b f⁻¹) (mul_nonneg hp ha'))
    have i0 := mul_nonneg hp ((d.pos z k b _).trans ix)
    have sum := d.collect (f:=f) (g:=f) (k:=k) z b
      (fun i e => d.cost z k e (along (d.axis i) f⁻¹)) i0 (le_refl 0) (by
        intro i e he
        dsimp only
        rw [zero_mul,add_zero,d.congr z _ _ (along_recip z hf hn _),
          d.cost_neg (f:=f⁻¹ * f⁻¹ * along (d.axis i) f) z ((hh.mul hh).mul (smooth_along hf _))]
        exact (d.cost_prod z (hh.mul hh) (smooth_along hf _) k e).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((d.smaller z he k _).trans ix) hp) (d.pos z _ _ _)))
    rw [zero_mul,add_zero] at sum
    rw [cost,invMajor]
    exact add_le_add ha (sum.trans (mul_le_mul_of_nonneg_left hc i0))

end Frame

end HD44.Six.Counts.SparseRank.Tilt.Jet
