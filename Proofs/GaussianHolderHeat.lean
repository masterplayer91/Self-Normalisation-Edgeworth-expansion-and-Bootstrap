import PopulationAssembly

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open Finset Real Filter MeasureTheory Specification Experiments
open scoped BigOperators Topology

/-- Positive product of heat profiles, written in logarithmic coordinates. -/
def product {p} (ψ : Fin p → ℝ → ℝ → ℝ) (t : ℝ) (z : Vec p) :=
  Real.exp (∑ j, ψ j t (z j))

def line {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p) (x : ℝ) : Vec p :=
  fun j => z j + A j l*x

private theorem lineD {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p) (x : ℝ) (j : Fin p) :
    HasDerivAt (fun y => line A l z y j) (A j l) x := by
  simpa [line] using ((hasDerivAt_id x).const_mul (A j l)).const_add (z j)

private theorem position {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p)
    (ψ : Fin p → ℝ → ℝ → ℝ) (t x : ℝ) (b : Fin p → ℝ → ℝ)
    (hψ : ∀ j y, HasDerivAt (ψ j t) (b j y) y) :
    HasDerivAt (fun y => product ψ t (line A l z y))
      (product ψ t (line A l z x)*(∑ j, b j (line A l z x j)*A j l)) x := by
  apply HasDerivAt.exp
  exact HasDerivAt.sum (fun j _ => (hψ j _).comp x (lineD A l z x j))

private theorem curvature {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p)
    (ψ : Fin p → ℝ → ℝ → ℝ) (t : ℝ) (b : Fin p → ℝ → ℝ) (c : Fin p → ℝ)
    (hψ : ∀ j y, HasDerivAt (ψ j t) (b j y) y)
    (h2 : ∀ j, HasDerivAt (b j) (c j) (z j)) :
    deriv (deriv (fun y => product ψ t (line A l z y))) 0 =
      product ψ t z*((∑ j, b j (z j)*A j l)^2 + ∑ j, c j*(A j l)^2) := by
  have eqD : deriv (fun y => product ψ t (line A l z y)) =
             (fun x => product ψ t (line A l z x)*(∑ j, b j (line A l z x j)*A j l)) :=
    funext (fun x => (position A l z ψ t x b hψ).deriv)
  rw [eqD]
  have second : HasDerivAt (fun x => ∑ j, b j (line A l z x j)*A j l)
      (∑ j, c j*A j l*A j l) 0 := by
    apply HasDerivAt.sum; intro j _
    have h : HasDerivAt (b j) (c j) (line A l z 0 j) := by simpa [line] using h2 j
    exact (h.comp 0 (lineD A l z 0 j)).mul_const _
  have h := ((position A l z ψ t 0 b hψ).mul second).deriv
  simp [line] at h
  convert h using 1
  · have sum : (∑ j, c j*A j l*A j l) = ∑ j, c j*(A j l)^2 :=
      sum_congr rfl (fun j _ => by ring)
    have l0 : line A l z 0=z := by funext i; simp [line]
    rw [sum,l0]; ring

/-- The carré-du-champ term in the Gaussian product inequality is nonnegative
under the actual upper spectral bound on the row covariance and normalized
marginals. This is a differential inequality for genuine second derivatives
of the positive product; it is uniform in the number of coordinates. -/
theorem product_heat_supersolution {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {κ K : ℝ} (row : standardRows P) (spec : spectralBounds P κ K)
    (factor : ∀ i j,(∑ l,A i l*A j l)=correl P i j)
    (ψ : Fin p → ℝ → ℝ → ℝ) (t : ℝ) (z : Vec p)
    (b : Fin p → ℝ → ℝ) (c v : Fin p → ℝ)
    (timeDer : ∀ j, HasDerivAt (fun u => ψ j u (z j)) (v j) t)
    (spaceDer : ∀ j y, HasDerivAt (ψ j t) (b j y) y)
    (curvDer : ∀ j, HasDerivAt (b j) (c j) (z j))
    (scalarHeat : ∀ j, 2*v j = c j + K*(b j (z j))^2) :
    0 ≤ 2*deriv (fun u => product ψ u z) t - ∑ l, deriv (deriv (fun y => product ψ t (line A l z y))) 0 := by
  let d := fun j => b j (z j)
  have tm := (HasDerivAt.sum (u:=univ) (fun j _ => timeDer j)).exp.deriv
  change deriv (fun u => product ψ u z) t = product ψ t z*(∑ j, v j) at tm
  rw [tm]
  simp_rw [curvature A _ z ψ t b c spaceDer curvDer]
  rw [←mul_sum,Finset.sum_add_distrib]
  have diag : ∀ i, ∑l,(A i l)^2=1 := by
    intro i; simpa [pow_two] using (factor i i).trans (row i).2
  have curv : (∑ l,∑ j,c j*(A j l)^2)=∑ j,c j := by
    rw [sum_comm];simp_rw [←mul_sum,diag,mul_one]
  have gram : (∑l,(∑j,d j*A j l)^2) = ∑i,∑j,d i*correl P i j*d j := by
    have h := EmpiricalGram.gram_sample_form (f:=fun j l => A j l) (x:=fun l : Fin p => l) (z:=d)
    rw [←h]
    unfold EmpiricalGram.form EmpiricalGram.empiricalGram
    simp only [id_eq,factor]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  have tcalc : 2*(∑ j,v j) = (∑ j,c j)+K*∑ j,(d j)^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]; exact sum_congr rfl (fun j _ => scalarHeat j)
  have ps := (spec d).2
  change 0 ≤ 2*(product ψ t z*(∑ j,v j))-product ψ t z*((∑ l,(∑ j,d j*A j l)^2)+(∑ l,∑ j,c j*(A j l)^2))
  rw [curv,gram]
  have ep : 0≤product ψ t z := (Real.exp_pos _).le
  nlinarith only [mul_le_mul_of_nonneg_left ps ep, congrArg (fun x => product ψ t z*x) tcalc]

/-- Column Laplacian for the physical Gaussian factor. -/
theorem column_curvature {p} (A : Matrix (Fin p) (Fin p) ℝ) (l : Fin p) (z : Vec p)
    (ψ : Fin p → ℝ → ℝ → ℝ) (t : ℝ) (b : Fin p → ℝ → ℝ) (c : Fin p → ℝ)
    (hψ : ∀ j y, HasDerivAt (ψ j t) (b j y) y)
    (h2 : ∀ j, HasDerivAt (b j) (c j) (z j)) :
    deriv (deriv (fun y => product ψ t (line A l z y))) 0 =
      product ψ t z*((∑ j, b j (z j)*A j l)^2 + ∑ j, c j*(A j l)^2) :=
  curvature A l z ψ t b c hψ h2

end SelfNormalized.GaussianHolderHeat
