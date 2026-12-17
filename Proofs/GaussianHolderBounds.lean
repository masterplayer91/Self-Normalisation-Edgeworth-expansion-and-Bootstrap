import GaussianHolderComparison

noncomputable section
namespace SelfNormalized.GaussianHolderHeat
open Real Finset Filter MeasureTheory ProbabilityTheory ScalarEdgeworth Specification PopulationAssembly
open scoped BigOperators Topology

/-- Existence of a finite absolute bound on the specified domain. Constants
here may depend on fixed p; their size disappears in Gaussian interpolation. -/
def bounded {T : Type*} (f : T → ℝ) := ∃ M : ℝ, 0≤M ∧ ∀ y, |f y|≤M
namespace bounded
variable {T : Type*} {f g : T → ℝ}

theorem const (a : ℝ) : bounded (fun _ : T => a) := ⟨|a|,abs_nonneg _,fun _=>le_rfl⟩
theorem add (hf : bounded f) (hg : bounded g) : bounded (fun y => f y+g y) := by
  obtain ⟨M,hM,h⟩ := hf;obtain ⟨N,hN,j⟩ := hg
  exact ⟨M+N,add_nonneg hM hN,fun y=>(abs_add_le _ _).trans (add_le_add (h y) (j y))⟩
theorem neg (hf : bounded f) : bounded (fun y=>-f y) := by simpa [bounded] using hf
theorem mul (hf : bounded f) (hg : bounded g) : bounded (fun y => f y*g y) := by
  obtain ⟨M,hM,h⟩ := hf;obtain ⟨N,hN,j⟩ := hg
  exact ⟨M*N,mul_nonneg hM hN,fun y=>by rw [abs_mul]; exact mul_le_mul (h y) (j y) (abs_nonneg _) hM⟩
theorem sq (hf : bounded f) : bounded (fun y=>f y^2) := by simpa only [pow_two] using hf.mul hf

theorem inv_of_lower {d : ℝ} (hd : 0<d) (h : ∀ y, d≤f y) : bounded (fun y => (f y)⁻¹) := by
  refine ⟨d⁻¹,inv_nonneg.mpr hd.le,fun y=>?_⟩
  rw [abs_of_nonneg (inv_nonneg.mpr (hd.le.trans (h y)))];exact inv_anti₀ hd (h y)

theorem log_of_lower {d : ℝ} (hd : 0<d) (h : ∀ y, d≤f y) (hf : bounded f) : bounded (fun y => Real.log (f y)) := by
  obtain ⟨M,_,ub⟩ := hf
  refine ⟨|Real.log d|+|Real.log M|,by positivity,fun y => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [Real.log_le_log hd (h y),neg_abs_le (Real.log d),abs_nonneg (Real.log M)]
  · linarith [Real.log_le_log (hd.trans_le (h y)) ((le_abs_self _).trans (ub y)),le_abs_self (Real.log M),abs_nonneg (Real.log d)]

theorem exp (hf : bounded f) : bounded (fun y=>Real.exp (f y)) := by
  obtain ⟨M,_,ub⟩:=hf
  exact ⟨Real.exp M,(Real.exp_pos _).le,fun y=>by rw [abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.mpr ((le_abs_self _).trans (ub y))⟩
theorem sum {p : ℕ} (f : Fin p→T→ℝ) (h : ∀i,bounded (f i)) : bounded (fun y=>∑i,f i y) := by
  classical choose M hp hm using h
  exact ⟨∑i,M i,sum_nonneg (fun i _=>hp i),fun y=>(abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>hm i y))⟩
theorem comp {R : Type*} (hf : bounded f) (u : R→T) : bounded (fun y=>f (u y)) := by
  obtain ⟨M,hM,ub⟩:=hf; exact ⟨M,hM,fun y=>ub (u y)⟩
end bounded

def scalTheta (d t x : ℝ) := (d-x)/sqrt t
def dxSide (d t x : ℝ) := -density (scalTheta d t x)/sqrt t
def dxxSide (d t x : ℝ) := -(scalTheta d t x)*density (scalTheta d t x)/(sqrt t)^2
def dtSide (d t x : ℝ) := -(scalTheta d t x)*density (scalTheta d t x)/(2*(sqrt t)^2)
def dxInterval (v a b t x : ℝ) := v*dxSide b t x + (-v)*dxSide a t x
def dxxInterval (v a b t x : ℝ) := v*dxxSide b t x + (-v)*dxxSide a t x
def dtInterval (v a b t x : ℝ) := v*dtSide b t x + (-v)*dtSide a t x

def logI (K u v a b t x : ℝ) := Real.log (intervalProfile u v a b t x)/K
def bI (K u v a b t x : ℝ) := dxInterval v a b t x / intervalProfile u v a b t x /K
def cI (K u v a b t x : ℝ) :=
  ((dxxInterval v a b t x*intervalProfile u v a b t x-(dxInterval v a b t x)^2)/(intervalProfile u v a b t x)^2)/K
def vI (K u v a b t x : ℝ) := dtInterval v a b t x / intervalProfile u v a b t x/K

private theorem density_bounds : bounded density ∧ bounded (fun x=>x*density x) := by
  let c := (sqrt (2*Real.pi))⁻¹
  have cp : 0≤c := by dsimp [c];positivity
  have rn (x : ℝ) : 0≤density x := gaussianPDFReal_nonneg ..
  have b1 (x : ℝ) : density x ≤ c := by rw [density_closed]; apply mul_le_of_le_one_right cp; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  refine ⟨⟨c,cp,fun x=>by rw [abs_of_nonneg (rn x)];exact b1 x⟩,⟨c,cp,fun x=>?_⟩⟩
  have xx : |x| ≤ Real.exp (x^2/2) := by
    have w := Real.add_one_le_exp (x^2/2)
    have z := sq_nonneg (|x|-1); rw [sub_sq,sq_abs] at z; linarith
  rw [abs_mul,abs_of_nonneg (rn x),density_closed]
  have h := mul_le_mul_of_nonneg_right xx (by positivity : 0≤c*Real.exp (-(x^2)/2))
  calc _ ≤ Real.exp (x^2/2)*(c*Real.exp (-(x^2)/2)) := h
       _ = c := by rw [mul_left_comm,←Real.exp_add,show x^2/2+ -(x^2)/2=0 by ring,Real.exp_zero,mul_one]

/-- Exact scalar log-heat profiles and their first spatial, second spatial
and time derivatives are uniformly bounded on every positive-time strip,
uniformly over the moving scalar observation x. -/
theorem profile_strip_bounds {T : Type*} (t x : T→ℝ) {d K u v a b : ℝ} (hd : 0<d)
    (strip : ∀y,d≤t y) (order : a≤b) (out_pos : 0<u) (in_pos : 0<u+v) :
    bounded (fun y=>logI K u v a b (t y) (x y)) ∧ bounded (fun y=>bI K u v a b (t y) (x y)) ∧
    bounded (fun y=>cI K u v a b (t y) (x y)) ∧ bounded (fun y=>vI K u v a b (t y) (x y)) := by
  let P := fun y=>intervalProfile u v a b (t y) (x y)
  have hlow (y) : min u (u+v)≤P y := (profile_interval_bounds order).1
  have hpos := lt_min out_pos in_pos
  have ph : bounded P := by
    refine ⟨max u (u+v),out_pos.le.trans (le_max_left ..),fun y=>?_⟩
    rw [abs_of_nonneg (hpos.le.trans (hlow y))];exact (profile_interval_bounds order).2
  have Rp : bounded (fun y=>(sqrt (t y))⁻¹) := bounded.inv_of_lower (sqrt_pos.mpr hd) (fun y=>Real.sqrt_le_sqrt (strip y))
  have den := fun a=>density_bounds.1.comp (fun y=>scalTheta a (t y) (x y))
  have sc := fun a=>density_bounds.2.comp (fun y=>scalTheta a (t y) (x y))
  have Dx (a) : bounded (fun y=>dxSide a (t y) (x y)) := by simpa [dxSide,div_eq_mul_inv] using (den a).neg.mul Rp
  have Dxx (a) : bounded (fun y=>dxxSide a (t y) (x y)) := by simpa only [dxxSide,div_eq_mul_inv,inv_pow,neg_mul] using (sc a).neg.mul Rp.sq
  have Dt (a) : bounded (fun y=>dtSide a (t y) (x y)) := by
    convert ((sc a).neg.mul Rp.sq).mul (bounded.const (2:ℝ)⁻¹) using 1
    funext y; unfold dtSide;ring
  have comb (f : ℝ→ℝ→ℝ→ℝ) (hf : ∀d,bounded (fun y=>f d (t y) (x y))) :=
       ((bounded.const v).mul (hf b)).add ((bounded.const (-v)).mul (hf a))
  have bx := (comb _ Dx); have bxx := (comb _ Dxx); have bt := (comb _ Dt)
  have Pi := bounded.inv_of_lower hpos hlow
  have ki := bounded.const (T:=T) K⁻¹
  refine ⟨?_,?_,?_,?_⟩
  · exact (ph.log_of_lower hpos hlow).mul ki
  · exact (bx.mul Pi).mul ki
  · simpa only [cI,div_eq_mul_inv,inv_pow,sub_eq_add_neg,dxInterval,dxxInterval,P] using
        ((((bxx.mul ph).add bx.sq.neg).mul Pi.sq).mul ki)
  · exact (bt.mul Pi).mul ki

end SelfNormalized.GaussianHolderHeat
