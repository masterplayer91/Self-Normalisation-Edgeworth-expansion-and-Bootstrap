import PaperVerified
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalGaussian
open Experiments Specification OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil)

def rad (p:ℕ) (l:ℝ) (x:Vec p):ℝ := exp (-(l/2)*qsize x)
def mass (p:ℕ) (l:ℝ):ℝ:=∫x,rad p l x
theorem rad_int (p:ℕ) {l:ℝ}(lp:0<l):Integrable (rad p l):=radial_integrable (l/2) (by positivity)
theorem mass_pos (p:ℕ){l:ℝ}(lp:0<l):0<mass p l:=integral_exp_pos (rad_int p lp)

theorem shape_int {p:ℕ}(H:Matrix (Fin p) (Fin p) ℝ){l:ℝ}(lp:0<l)
    (lo:∀x,l*qsize x≤bil H x x):Integrable (shape H):=by
  apply (rad_int p lp).mono' ((show Measurable (shape H) by unfold shape bil;fun_prop).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (show 0<shape H x by exact exp_pos _)]
  apply exp_le_exp.mpr
  linarith [lo x]

def floorDensity (p:ℕ)(l u B:ℝ):ℝ := exp (-(u*p*B^2)/2)/mass p l

theorem floorDensity_pos (p:ℕ){l u B:ℝ}(lp:0<l):0<floorDensity p l u B:=
  div_pos (exp_pos _) (mass_pos p lp)

theorem bounded_mass_lower {p:ℕ}(A H:Matrix (Fin p) (Fin p) ℝ)
    (inv:H*(A*A.transpose)=1) {l u B:ℝ}(lp:0<l)(up:0≤u)(Bn:0≤B)
    (lo:∀x,l*qsize x≤bil H x x)(hi:∀x,bil H x x≤u*qsize x)
    (S:Set (Vec p))(mS:MeasurableSet S)(fv:volume S≠⊤)(inside:∀x∈S,∀i,|x i|≤B):
    floorDensity p l u B*volume.real S≤(factorLaw A).real S:=by
  have hiH:=shape_int H lp lo
  have pos:0<∫y,shape H y:=integral_exp_pos hiH
  have dens(y)(hy:y∈S):exp (-(u*p*B^2)/2) ≤ shape H y:=by
    apply exp_le_exp.mpr
    have norm:qsize y≤p*B^2:=by
      calc _≤∑i:Fin p,B^2:=Finset.sum_le_sum (fun i _=>by simpa using pow_le_pow_left₀ (abs_nonneg _) (inside y hy i) 2)
           _=p*B^2:=by simp
    linarith [hi y,mul_le_mul_of_nonneg_left norm up]
  have J:exp (-(u*p*B^2)/2)*volume.real S≤∫y in S, shape H y:=by
    simpa only [mul_comm] using setIntegral_ge_of_const_le mS fv dens hiH.integrableOn
  have m: (∫y,shape H y)≤mass p l:=by
    apply integral_mono hiH (rad_int _ lp)
    intro y;apply exp_le_exp.mpr;linarith [lo y]
  rw [factorLaw_boundary A S mS,PositiveScalar.gaussianBoundary_precision A H inv S mS]
  unfold floorDensity;change _≤(∫y in S,shape H y)/(∫y,shape H y)
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right J (mass_pos _ lp).le).trans
     (div_le_div_of_nonneg_left (setIntegral_nonneg mS (fun y _=>(exp_pos _).le)) pos m)

end SelfNormalized.EmpiricalGaussian
