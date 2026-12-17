import HD44.TrialPolySign
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff Matrix
open Winner (dot freq V spatial)

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

variable {x₀ : Arr p} {r : ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

open HD44.Six.Osc.Cubic.Observed (CovArray submatch localRows maskRows mask_rows)
variable {Q : X → CovArray p} {l : X → Vec p}
theorem factor_near (L : Tilt.Lift D I) {H : X → Square p}
    (smooth : ∀ i j, ContDiffAt ℝ ∞ (fun u => H u i j) x)
    (zero : H x = 0) (sym : ∀ u,(H u)ᵀ = H u)
    : ∀ᶠ u in 𝓝 x, ∃ A : Square n, A * Aᵀ = 1 + extend L (H u) := by
  obtain ⟨g,hg,sg,eg⟩ := solutions n
  let F : X → Pair n := fun u => (target L (H u),0)
  have z : F x = 0 := by ext <;> simp [F,target,extend,zero]
  have c : ContDiffAt ℝ ∞ F x := (target_smooth L smooth).prodMk contDiffAt_const
  have tf : Tendsto F (𝓝 x) (𝓝 0) := by rw [← z];exact c.continuousAt
  filter_upwards [tf.eventually eg] with u he
  change sys (g (F u)) = (target L (H u),0) at he
  have m (i j) : target L (H u) (i,j) = target L (H u) (j,i) := by
    have w := congrArg (fun A : Square n => A j i) (extend_symm L (sym u))
    exact congrArg (fun a : ℝ => a / 4) w
  have b := solves_cov he m
  have a : 4 • mat (target L (H u)) = extend L (H u) := by
    ext i j
    simp only [Matrix.smul_apply,mat,Matrix.of_apply,target,nsmul_eq_mul]
    norm_num
    ring
  rw [a] at b
  exact ⟨_,b⟩

theorem local_submatch (L : Tilt.Lift D I) (sq : ContDiffAt ℝ ∞ Q x)
    (sym : ∀ u i j,Q u i j = Q u j i) (eq : Q x = gram D) :
    ∀ᶠ u in 𝓝 x, submatch (Q u) I (localRows (Q u) I) := by
  have z : delta D (Q x) 1 = 0 := by ext; simp [delta,eq]
  have h := factor_near L (H := fun u => delta D (Q u) 1)
    (delta_smooth D sq contDiffAt_const) z (delta_symm D sym 1)
  filter_upwards [h] with u hu
  obtain ⟨R,e⟩ := hu
  exact selected_match (pullback_match L e (fun _ => one_pos))

theorem signed_pull (D : Rows n p) (R : Square n) {a b l : Vec p} (I : Finset (Fin p))
    (σ : I → Bool) (ap : ∀ i,0 < a i) (e : ∀ i,l i * a i = b i) :
    (stdPi (Fin n)).real (signed (pullback D R a) l I σ) =
      transformed (signed D b I σ) R := by
  unfold transformed
  congr 1
  ext z
  simp only [signed,Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  change (l j < if σ j then Tilt.col (pullback D R a) j z else -Tilt.col (pullback D R a) j z) ↔ _
  rw [pullback_col]
  split
  · rw [lt_div_iff₀ (ap _),e];rfl
  · rw [← neg_div,lt_div_iff₀ (ap _),e];rfl

/-- Vary both the selected covariance and a separate threshold for every
selected coordinate. Signs are fixed for this branch of the orthant split. -/
theorem sector_smooth (L : Tilt.Lift D I) (sq : ContDiffAt ℝ ∞ Q x)
    (sl : ContDiffAt ℝ ∞ l x) (sym : ∀ u i j,Q u i j = Q u j i) (eq : Q x = gram D)
    (pos : ∀ i,0 < l x i) (σ : I → Bool) :
    ContDiffAt ℝ ∞ (fun u => sector (Q u) (l u) I σ) x := by
  let a : X → Vec p := fun u i => l x i / l u i
  have sa : ContDiffAt ℝ ∞ a x := contDiffAt_pi.mpr fun i =>
    contDiffAt_const.div (contDiffAt_pi.mp sl i) (pos i).ne'
  have z : delta D (Q x) (a x) = 0 := by
    ext i j
    simp [delta,a,eq,div_self (pos i).ne',div_self (pos j).ne']
  refine transfer L (delta_smooth D sq sa) z (fun u => delta_symm D sym (a u) u)
    (sign_meas D (l x) I σ) ?_
  have lp : ∀ᶠ u in 𝓝 x,∀ i,0 < l u i := Filter.eventually_all.mpr fun i =>
    (contDiffAt_pi.mp sl i).continuousAt.eventually (lt_mem_nhds (pos i))
  filter_upwards [lp] with u hu
  intro R hr
  have ap : ∀ i,0 < a u i := fun i => div_pos (pos i) (hu i)
  have g := pullback_match L hr ap
  have t := selected_match g
  unfold submatch at t
  refine Eq.trans (selected_law (I:=I) (F := (localRows (Q u) I).2)
    (G:=pullback D R (a u)) (fun i hi j hj => (t i hi j hj).trans (g i hi j hj).symm)
    (l u) σ) ?_
  exact signed_pull D R I σ ap (fun i => mul_div_cancel₀ _ (hu i).ne')

end HD44.Six.Counts.SparseRank.TrialPoly
