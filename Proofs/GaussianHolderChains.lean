import GaussianHolderEndpoints

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification Experiments PopulationAssembly
open scoped BigOperators Topology

/-- A joint time/position derivative for the normal half-space profile. -/
theorem halfspace_along (a t : ℝ) (ht : 0<t) (x : ℝ→ℝ) (v : ℝ) (hx : HasDerivAt x v t) :
    let h := halfspace_heat a t ht
    HasDerivAt (fun τ => halfSpace a τ (x τ)) (h.dt (x t)+h.dx (x t)*v) t := by
  dsimp only
  let y := (a-x t)/sqrt t
  have d := (hx.const_sub a).div (Real.hasDerivAt_sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne'
  convert (cdf_derivative y).comp t d using 1
  dsimp [halfspace_heat,y]
  have rp := Real.sqrt_pos.mpr ht
  generalize Real.sqrt t = r at rp ⊢
  field_simp [rp.ne'];ring

theorem interval_along (u v a b t : ℝ) (ht : 0<t) (x : ℝ→ℝ) (v₀ : ℝ) (hx : HasDerivAt x v₀ t) :
    let h := interval_heat u v a b t ht
    HasDerivAt (fun τ => intervalProfile u v a b τ (x τ)) (h.dt (x t)+h.dx (x t)*v₀) t := by
  have h := ((halfspace_along b t ht x v₀ hx).const_mul v).const_add u
  have k := h.add ((halfspace_along a t ht x v₀ hx).const_mul (-v))
  convert k using 1
  dsimp [interval_heat,ScalarHeat.lin,ScalarHeat.constant];ring

/-- Source-space first derivatives and the second derivatives along columns
of the actual Gaussian factor. -/
def gradForm {p} (ψ : Fin p → ℝ→ℝ→ℝ) (b : Fin p → ℝ→ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (z : Vec p) (l : Fin p) := product ψ t z*(∑j,b j (z j)*A j l)
def curvForm {p} (ψ : Fin p → ℝ→ℝ→ℝ) (b c : Fin p → ℝ→ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (z : Vec p) (l : Fin p) := product ψ t z*((∑j,b j (z j)*A j l)^2+∑j,c j (z j)*(A j l)^2)

def latent {p} (A : Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) (g : Vec p) : Vec p := fun j => σ*correlatedObservation A g j

private theorem latent_insert_der {p} (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (σ : ℝ)
    (l : Fin (p+1)) (r : Vec p) (x : ℝ) (j : Fin (p+1)) :
    HasDerivAt (fun y => latent A σ (l.insertNth y r) j) (σ*A j l) x := by
  have eqn : (fun y => latent A σ (l.insertNth y r) j) =
      fun y => σ*(A j l*y+∑ i,A j (l.succAbove i)*r i) := by
    funext y; unfold latent correlatedObservation
    rw [l.sum_univ_succAbove];simp
  rw [eqn]
  simpa using ((((hasDerivAt_id x).const_mul (A j l)).add_const (∑ i,A j (l.succAbove i)*r i)).const_mul σ)

/-- Changing one latent Gaussian coordinate differentiates the gradient form
into the corresponding spatial curvature times σ (the actual scalar noise scale). -/
theorem latent_gradient_der {p} (ψ : Fin (p+1) → ℝ→ℝ→ℝ) (b c : Fin (p+1) → ℝ→ℝ)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (σ t : ℝ) (l : Fin (p+1)) (r : Vec p) (x : ℝ)
    (hb : ∀j y,HasDerivAt (ψ j t) (b j y) y) (hc : ∀j y,HasDerivAt (b j) (c j y) y) :
    HasDerivAt (fun y => gradForm ψ b A t (latent A σ (l.insertNth y r)) l)
      (σ*curvForm ψ b c A t (latent A σ (l.insertNth x r)) l) x := by
  let z := fun y => latent A σ (l.insertNth y r)
  have h := fun j => (hb j _).comp x (latent_insert_der A σ l r x j)
  have u := (HasDerivAt.sum (u:=univ) (fun j _ => h j)).exp
  have v := HasDerivAt.sum (u:=univ) (fun j _ => (((hc j _).comp x (latent_insert_der A σ l r x j)).mul_const (A j l)))
  have d := u.mul v
  have sum1 : (∑j,b j (z x j)*(σ*A j l))=σ*∑j,b j (z x j)*A j l := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  have sum2 : (∑j,c j (z x j)*(σ*A j l)*A j l)=σ*∑j,c j (z x j)*(A j l)^2 := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  convert d using 1
  dsimp only [curvForm,product]
  change _ = ((_*∑j,b j (z x j)*(σ*A j l))*_)+_*∑j,c j (z x j)*(σ*A j l)*A j l
  rw [sum1,sum2]; dsimp only [z,Function.comp_apply]; ring

/-- The joint chain rule for the moving latent Gaussian point. Its drift is
a sum of the *same* gradient forms as in `latent_gradient_der`. -/
theorem latent_time_der {p} (ψ : Fin p → ℝ→ℝ→ℝ) (b v : Fin p → ℝ→ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (σ : ℝ→ℝ) (s' t : ℝ) (g : Vec p) (hs : HasDerivAt σ s' t)
    (hd : ∀ j x ω, HasDerivAt x ω t → HasDerivAt (fun τ => ψ j τ (x τ)) (v j (x t)+b j (x t)*ω) t) :
    let z := latent A (σ t) g
    HasDerivAt (fun τ => product ψ τ (latent A (σ τ) g))
      (product ψ t z*(∑ j, v j (z j)) + s'*(∑ l,g l*gradForm ψ b A t z l)) t := by
  let z := latent A (σ t) g
  have hj (j : Fin p) := hd j (fun τ => latent A (σ τ) g j) (s'*correlatedObservation A g j)
      (hs.mul_const _)
  have h := (HasDerivAt.sum (u:=univ) (fun j _ => hj j)).exp
  convert h using 1
  dsimp only [gradForm]
  change _ = product ψ t z*(∑j,(v j (z j)+b j (z j)*(s'*correlatedObservation A g j)))
  rw [Finset.sum_add_distrib,mul_add]
  congr 1
  unfold correlatedObservation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun j l => product ψ t z * (b j (z j)*(s'*(A j l*g l))))]
  apply sum_congr rfl;intro l _; apply sum_congr rfl;intro j _; ring

end SelfNormalized.GaussianHolderHeat
