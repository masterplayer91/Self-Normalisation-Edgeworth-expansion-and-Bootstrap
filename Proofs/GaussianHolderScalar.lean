import GaussianHolderHeat

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open Real Finset ScalarEdgeworth Specification Experiments
open scoped BigOperators

/-- Differentiated scalar heat data. The time and space derivatives here are
actual calculus derivatives at the chosen time, with the usual heat equation. -/
structure ScalarHeat (F : ℝ → ℝ → ℝ) (t : ℝ) where
  dx : ℝ → ℝ
  dxx : ℝ → ℝ
  dt : ℝ → ℝ
  first : ∀ x, HasDerivAt (F t) (dx x) x
  second : ∀ x, HasDerivAt dx (dxx x) x
  time : ∀ x, HasDerivAt (fun u => F u x) (dt x) t
  heat : ∀ x, 2*dt x=dxx x

def halfSpace (a t x : ℝ) := gaussianCdf ((a-x)/Real.sqrt t)

/-- The actual normal heat transform of a half-line. The exact formula also
provides the physical profiles for intervals and their two exterior tails. -/
def halfspace_heat (a t : ℝ) (ht : 0<t) : ScalarHeat (halfSpace a) t := by
  let r := Real.sqrt t
  let θ := fun x => (a-x)/r
  have hr : r≠0 := (Real.sqrt_pos.mpr ht).ne'
  have hθ (x : ℝ) : HasDerivAt θ (-1/r) x := by
    simpa [θ] using ((hasDerivAt_id x).const_sub a).div_const r
  refine ⟨fun x => -density (θ x)/r, fun x => -(θ x)*density (θ x)/r^2,
    fun x => -(θ x)*density (θ x)/(2*r^2), ?_, ?_, ?_, ?_⟩
  · intro x
    convert (cdf_derivative (θ x)).comp x (hθ x) using 1
    dsimp [θ];ring
  · intro x
    convert (((density_derivative (θ x)).comp x (hθ x)).neg.div_const r) using 1
    ring
  · intro x
    have hd := (hasDerivAt_const t (a-x)).div (Real.hasDerivAt_sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne'
    have h := (cdf_derivative (θ x)).comp t hd
    convert h using 1
    dsimp [θ,r];field_simp [(Real.sqrt_pos.mpr ht).ne'];ring
  · intro x;ring

def ScalarHeat.constant (c t : ℝ) : ScalarHeat (fun _ _ => c) t :=
  ⟨0,0,0,fun x => hasDerivAt_const x c, fun x => hasDerivAt_const x 0,
    fun _ => hasDerivAt_const t c, fun _ => by simp⟩

def ScalarHeat.lin {F G : ℝ → ℝ → ℝ} {t : ℝ} (hF : ScalarHeat F t)
    (hG : ScalarHeat G t) (a : ℝ) : ScalarHeat (fun u x => F u x+a*G u x) t := by
  refine ⟨fun x => hF.dx x+a*hG.dx x,fun x => hF.dxx x+a*hG.dxx x,
    fun x => hF.dt x+a*hG.dt x,fun x => (hF.first x).add ((hG.first x).const_mul a),
    fun x => (hF.second x).add ((hG.second x).const_mul a),
    fun x => (hF.time x).add ((hG.time x).const_mul a),fun x => ?_⟩
  dsimp only; rw [←hF.heat x,←hG.heat x]; ring

/-- All scalar profiles needed for Gaussian Hölder on a bounded interval are in
this class, including strictly positive regularizations of its indicator. -/
def intervalProfile (u v a b t x : ℝ) := (u + v*halfSpace b t x) + (-v)*halfSpace a t x

def interval_heat (u v a b t : ℝ) (ht : 0<t) : ScalarHeat (intervalProfile u v a b) t :=
  ((ScalarHeat.constant u t).lin (halfspace_heat b t ht) v).lin (halfspace_heat a t ht) (-v)

/-- The logarithmic change of the scalar heat equation gives the precise
quadratic gradient term needed in the product supersolution. -/
theorem log_heat {F : ℝ → ℝ → ℝ} {t K : ℝ} (hK : 0<K) (h : ScalarHeat F t)
    (pos : ∀ x, 0<F t x) :
    let ψ := fun u x => Real.log (F u x)/K
    let b := fun x => (h.dx x /F t x)/K
    let c := fun x => ((h.dxx x*F t x-(h.dx x)^2)/(F t x)^2)/K
    let v := fun x => (h.dt x/F t x)/K
    (∀ x, HasDerivAt (fun u => ψ u x) (v x) t) ∧ (∀ x, HasDerivAt (ψ t) (b x) x) ∧
    (∀ x, HasDerivAt b (c x) x) ∧ (∀ x, 2*v x = c x+K*(b x)^2) := by
  dsimp only
  refine ⟨fun x=> ((h.time x).log (pos x).ne').div_const K,
      fun x => ((h.first x).log (pos x).ne').div_const K,fun x => ?_,fun x => ?_⟩
  · simpa only [pow_two] using ((h.second x).div (h.first x) (pos x).ne').div_const K
  · rw [←h.heat x];field_simp [hK.ne',(pos x).ne'];ring

/-- The heat-flow differential inequality instantiated with the actual
normal-CDF formulas on all coordinates. No scalar heat input is assumed. -/
theorem gaussian_interval_heat_supersolution {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {κ K : ℝ} (hK : 0<K) (row : standardRows P) (spec : spectralBounds P κ K)
    (factor : ∀ i j,(∑ l,A i l*A j l)=correl P i j)
    (u v a b z : Vec p) (t : ℝ) (ht : 0<t) (pos : ∀ i x, 0 < intervalProfile (u i) (v i) (a i) (b i) t x) :
    let ψ := fun i τ x => Real.log (intervalProfile (u i) (v i) (a i) (b i) τ x)/K
    0 ≤ 2*deriv (fun τ => product ψ τ z) t - ∑ l, deriv (deriv (fun y => product ψ t (line A l z y))) 0 := by
  let H := fun i => interval_heat (u i) (v i) (a i) (b i) t ht
  have F := fun i => log_heat hK (H i) (pos i)
  apply product_heat_supersolution P A row spec factor _ _ _ _ _ _
  · exact fun j => (F j).1 (z j)
  · exact fun j => (F j).2.1
  · exact fun j => (F j).2.2.1 (z j)
  · exact fun j => (F j).2.2.2 (z j)

end SelfNormalized.GaussianHolderHeat
