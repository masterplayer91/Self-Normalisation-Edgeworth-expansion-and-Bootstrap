import DeleteRecursion
open MeasureTheory Real Set
open scoped BigOperators ENNReal symmDiff
noncomputable section
namespace SelfNormalized.FaceDeletion
open SelfNormalized.Deletion SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.PopulationAssembly SelfNormalized.EndpointVariance

/-- Concrete retained rectangle clipping comparison using only truncated scalar tails.
The original scalar tail input of `retained_entries` is now derived by induction.
The lower sample-size barrier F is invariant under marked-row deletion. -/
theorem retained_from_clipped {p m:ℕ} {ι:Type*} [Fintype ι] (P:RowLaw p) (I:Fin p→Set ℝ)
    (D:ι→Set ℝ) (j:ι→Fin p) (s:ι→Bool) (t:ι→ℝ) {τ q M K B F H U:ℝ}
    (tp:0<τ) (q0:0≤q) (M0:0≤M) (bp:0≤B) (bk:0≤K) (big:centralFactor≤B) (base:2*K≤B)
    (fp:0≤F) (far:∀i,F+(t i)^2/2≤(m+1:ℕ)) (ht:∀i,0≤t i ∧ t i≤H) (mom:momentBound P q M)
    (dme:∀i,MeasurableSet (D i)) (rep:∀v:Vec p,v∈box I ↔ ∀i,signed (s i) (v (j i))∈D i)
    (stable:∀i,∀ y<t i,∀ z<t i,y∈D i ↔ z∈D i)
    (mark: ((m+1:ℕ):ℝ)*(M/τ^q)*(2*exp 1)≤1/2)
    (cut:∀i,∀ k≤m+1,∀ z:ℝ,2≤z → z≤H → F+z^2/2≤k →
      upper ((P:Measure (Vec p)).map (col (j i) (s i))) k (truncate τ) z≤K*gaussianTail z)
    (faces:(∑ i,gaussianTail (t i))≤U) :
    |rectangleMass P (m+1) (box I) - (rowArray (m+1) P).real
      {x|modifiedStatistic τ CapFourier.root0 x∈box I}|≤
      max centralFactor (4*exp 1*B)*((m+1:ℕ)*(M/τ^q))*U := by
  apply retained_entries P I D j s t tp q0 M0 bp mom (fun i=>(ht i).1) dme rep stable _ faces
  intro i hi f hf μ
  let u:=sqrt ((t i)^2-2)
  have u0 : 0≤u := sqrt_nonneg _
  have u2 : u^2=(t i)^2-2 := sq_sqrt (by nlinarith)
  have uh : u≤H := (show u≤t i by
    dsimp [u];exact (sqrt_le_iff).mpr ⟨(ht i).1,by linarith⟩).trans (ht i).2
  have keep : F+u^2/2≤m := by have x:=far i;push_cast at x;rw [u2];linarith
  have cm : Measurable (col (j i) (s i)) := by unfold col;cases s i <;> simp [signed] <;> fun_prop
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map cm.aemeasurable
  have mkb : μ.real (marks τ)≤M/τ^q := by
    have mm:MeasurableSet (marks τ) := measurableSet_lt measurable_const measurable_id.abs
    dsimp only [μ];rw [map_measureReal_apply cm mm]
    have e : (col (j i) (s i))⁻¹' marks τ={x | τ < |x (j i)|} := by
      ext x;cases h:s i <;> simp [marks,col,signed,h]
    rw [e];simpa using CutProjection.projection_deletion P {j i} mom q0 tp
  have mk := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mkb (Nat.cast_nonneg (m+1)))
    (by positivity : 0≤2*exp 1)).trans mark
  have r := restore_uniform μ τ (m+1) fp bp big base mk (cut i) m (by omega) u u0 uh keep
  apply le_trans (measureReal_mono (show {x:Fin m→ℝ | u<root (fun l=>f (x l))}⊆
    {x:Fin m→ℝ | u≤root (fun l=>f (x l))} from fun x h=>(show u<root (fun l=>f (x l)) from h).le))
  change upper μ m f u≤B*gaussianTail u
  rcases hf with hf|hf
  · rw [hf];exact r
  · have e : f=truncate τ := hf;rw [e]
    by_cases small : u<2
    · have z:=gaussian_mass_budget (t:=u) (k:=2) (by nlinarith)
      norm_num only [show (2:ℝ)*2=4 by norm_num] at z
      have c : 0<(sqrt (2*π))⁻¹*exp (-1) := by positivity
      have one: 1≤centralFactor*gaussianTail u := by unfold centralFactor;rw [div_mul_eq_mul_div,le_div_iff₀ c];linarith
      exact (measureReal_le_one (μ:=iid μ m)).trans (one.trans (mul_le_mul_of_nonneg_right big ENNReal.toReal_nonneg))
    · exact (cut i m (by omega) u (le_of_not_gt small) uh keep).trans
        (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)
end SelfNormalized.FaceDeletion
end
