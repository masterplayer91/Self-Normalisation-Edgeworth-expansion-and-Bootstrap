import HD44.VSplitJoint
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic
open Counts.SparseRank (popLinear pop_meas kernelBlock tailKernel)
open Correction (Faces)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {σ r B b : ℝ}
  {P : RowLaw p} {I : Finset (Fin p)} {D : Set (Rows n p)} {Y : Faces n p}
  {a t s : Vec p}

theorem spatialProd_orthant (Y : Faces n p) (a s t : Vec p) (I : Finset (Fin p))
    (σ : ℝ) (X : Rows n p) :
    (∫ x in orthant I t, spatialProd Y a s I σ X x) =
      ∏ j : I,∫ x,cutDensity σ (point Y a s X j) (t j) x := by
  rw [←integral_indicator (orthant_meas I t)]
  refine Eq.trans ?_ (integral_fintype_prod_eq_prod (E:=fun _ => ℝ) I
    (fun j => cutDensity σ (point Y a s X j) (t j)))
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ orthant I t
  · rw [Set.indicator_of_mem hx]
    apply prod_congr rfl
    intro j _
    have hj : t j < x j := hx j
    simp [cutDensity,hj]
  · rw [Set.indicator_of_not_mem hx]
    change ¬∀ j : I,t j < x j at hx
    obtain ⟨j,h⟩ := not_forall.mp hx
    exact (prod_eq_zero (mem_univ j) (by simp [cutDensity,h])).symm

/-- For a fixed sample on the chart, the two tail events are disjoint
coordinatewise. Their product is a sum over the sign choices. -/
theorem observed_row_split (Y : Faces n p) (a : Vec p) (I : Finset (Fin p))
    (sp : 0 < σ) (r : ℝ) (X : Rows n p) (pos : ∀ j ∈ I,0 ≤ Y j X + r) :
    ∏ j ∈ I,tailKernel σ (popLinear n p j X) (Y j X+r) =
    ∑ u : I → Bool,∫ x in orthant I (fun j => a j+r),
      spatialProd Y a (selectSigns I u) I σ X x := by
  let f (j : I) (b : Bool) := ∫ x,
    cutDensity σ (signB b*popLinear n p j X-(Y j X-a j)) (a j+r) x
  rw [Finset.prod_subtype (p:=fun j => j ∈ I) I (fun j => Iff.rfl)]
  all_goals try exact (inferInstance : Fintype ↥I)
  have q (j : I) : tailKernel σ (popLinear n p j X) (Y j X+r) = ∑ b,f j b := by
    have e : Y j X+r = a j+r+(Y j X-a j) := by ring
    have h := pos j j.property
    rw [e] at h ⊢
    exact split_tail sp _ _ _ h
  simp_rw [q,Fintype.prod_sum f]
  apply sum_congr rfl
  intro u _
  rw [spatialProd_orthant]
  apply prod_congr rfl
  intro j _
  simp [f,point,selectSigns,j.property]

/-- Pass from the observed kernel to orthant integrals of chart-restricted
densities. No assumption about the distribution outside the chart is needed. -/
theorem observed_orthants (P : RowLaw p) (my : ∀ j,Measurable (Y j)) (a : Vec p)
    (md : MeasurableSet D) (I : Finset (Fin p)) (sp : 0 < σ) (r : ℝ)
    (pos : ∀ X ∈ D,∀ j ∈ I,0 ≤ Y j X + r) :
    kernelBlock (sample P n) (popLinear n p) Y I D σ r =
      Counts.SparseRank.Tiles.mass I (fun j => a j+r) (signedDensity P Y a D I σ) := by
  let O := orthant I (fun j => a j+r)
  have hi (u : I → Bool) := spatialProd_restrict P my a (selectSigns I u) D I sp O
  have eq (u : I → Bool) :
      (∫ x in O, signedDensity P Y a D I σ u x) =
      ∫ X in D, (∫ x in O, spatialProd Y a (selectSigns I u) I σ X x) ∂sample P n := by
    rw [signed_eq_spatial,←integral_integral_swap (hi u)]
  unfold kernelBlock Counts.SparseRank.Tiles.mass
  change _ = ∑ u, ∫ x in O, signedDensity P Y a D I σ u x
  simp_rw [eq]
  have hh (u : I → Bool) : Integrable
      (fun X => ∫ x in O,spatialProd Y a (selectSigns I u) I σ X x) ((sample P n).restrict D) :=
    (hi u).integral_prod_left
  rw [←integral_finset_sum _ (fun u _ => hh u)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem md] with X hx
  exact observed_row_split Y a I sp r X (pos X hx)

theorem observed_match {U : Set (I → ℝ)} (my : ∀ j,Measurable (Y j))
    (md : MeasurableSet D) (sp : 0 < σ)
    (m : Counts.SparseRank.Tiles.Match I (fun j => a j+r) U (signedDensity P Y a D I σ) b B)
    (pos : ∀ X ∈ D,∀ j ∈ I,0 ≤ Y j X + r) :
    |kernelBlock (sample P n) (popLinear n p) Y I D σ r - b| ≤ B := by
  rw [observed_orthants P my a md I sp r pos]
  exact m.bound (signed_integrableOn P my a D I sp _)

end HD44.Six.Osc.Retain
