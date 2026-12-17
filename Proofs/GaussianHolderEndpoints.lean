import GaussianHolderIntegral

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification PopulationAssembly
open scoped BigOperators Topology

theorem profile_interval_bounds {u v a b t x : ℝ} (hab : a≤b) :
    min u (u+v) ≤ intervalProfile u v a b t x ∧ intervalProfile u v a b t x ≤ max u (u+v) := by
  have mono : Monotone gaussianCdf := fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)
  have ha : 0≤halfSpace a t x := ENNReal.toReal_nonneg
  have hb : halfSpace b t x ≤ 1 := measureReal_le_one
  have h := mono (div_le_div_of_nonneg_right (sub_le_sub_right hab x) (Real.sqrt_nonneg t))
  change halfSpace a t x ≤ halfSpace b t x at h
  dsimp [intervalProfile]
  by_cases hv : 0 ≤ v
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    constructor <;> nlinarith [mul_nonneg hv (sub_nonneg.mpr h),mul_nonneg hv (show 0≤1-(halfSpace b t x-halfSpace a t x) by linarith)]
  · rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hv)) (sub_nonneg.mpr h),
            mul_nonneg (neg_nonneg.mpr (le_of_not_ge hv)) (show 0≤1-(halfSpace b t x-halfSpace a t x) by linarith)]

/-- The two values of each regularized binary interval test are sufficient to
ensure the positivity required by the logarithmic heat argument. -/
theorem genuine_positive_interval_supersolution {p : ℕ} (P : Experiments.RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (spec : spectralBounds P κ K)
    (factor : ∀ i j,(∑ l,A i l*A j l)=correl P i j)
    (u v a b z : Vec p) (t : ℝ) (ht : 0<t) (order : ∀j,a j≤b j)
    (out_pos : ∀j,0<u j) (in_pos : ∀j,0<u j+v j) :
    let ψ := fun i τ x => Real.log (intervalProfile (u i) (v i) (a i) (b i) τ x)/K
    0 ≤ 2*deriv (fun τ => product ψ τ z) t - ∑ l, deriv (deriv (fun y => product ψ t (line A l z y))) 0 :=
  gaussian_interval_heat_supersolution P A hK row spec factor u v a b z t ht
       (fun i x => (lt_min (out_pos i) (in_pos i)).trans_le (profile_interval_bounds (t:=t) (x:=x) (order i)).1)

end SelfNormalized.GaussianHolderHeat
