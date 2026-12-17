import PhysicalLowDisk
import EnvelopeBands
section
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments
open SelfNormalized.EndpointVariance
variable {p k n:ℕ}

theorem real_contracted (a:Vec k) (L:Fin k→Fin p→ℝ) :
    (fun i=>(arraySource a L i:ℂ))=contractedSource (contour a 0) L := by
  funext i;simp [arraySource,contractedSource,contour]

theorem retained_tilt_sources (J:Finset (Fin p)) (j:Fin k→Fin p) (sgn a t:Vec k)
    (sg:∀i,|sgn i|≤1) {y x C H h:ℝ} (hy:1≤y) (hx:1≤x) (hC:1≤C) (hH:0≤H) (hh:0≤h)
    (kbound:(k:ℝ)≤C*y^2) (Hbound:H≤C*x*y) (ht:∀i,|t i|≤H)
    (abound:(∑i,a i^2)≤(C*sqrt k*(1+H))^2) :
    let U:=loadingN j sgn h
    let V:=affineLoads (loadingS j h) t
    let F:=C*C*(1+C)+C
    (∑i∈J,|arraySource a U i|) ≤ h*(F*y^3*x) ∧
    (∑i∈J,|arraySource a V i|) ≤ h^2*(F*C*y^4*x^2/2) ∧
    (∀i,|a i| * |t i|≤F*C*y^4*x^2) := by
  intro U V F
  have geom:=retained_contour_geometry a (0:Vec k) t hC hx hy hH kbound Hbound ht abound
    (by simp; positivity)
  obtain ⟨num,base,_⟩:=physical_source_budgets J j sgn t sg (contour a 0) hh (show 0≤(0:ℝ) by norm_num) geom.1 geom.2
  have m (L:Fin k→Fin p→ℝ) : sourceMass J (contractedSource (contour a 0) L)=∑i∈J,|arraySource a L i| := by
    rw [←real_contracted,sourceMass];simp only [Complex.norm_real,Real.norm_eq_abs]
  have r:=base (0:Fin k→ℂ) (by simp)
  have equal:scatterSource (contractedSource (contour a 0) (loadingT j t h))
      (fun i l=>(loadingS j h i l:ℂ)) 0=contractedSource (contour a 0) (loadingT j t h):=by
    ext i;simp [scatterSource]
  rw [equal,m,add_zero] at r
  rw [m] at num
  refine ⟨num,by simpa only [V,affine_selected] using r,?_⟩
  intro i
  have one:=Finset.single_le_sum (f:=fun j:Fin k=>‖contour a 0 j*(t j:ℂ)‖)
    (fun l _=>norm_nonneg _) (Finset.mem_univ i)
  simpa [F,contour,norm_mul,Real.norm_eq_abs] using one.trans geom.2

theorem retained_transfer_budget {q M C ρ₀ ρ:ℝ} (hq:3≤q) (hm:0≤M) (C1:1≤C) (gap:ρ₀<ρ) :
    ∀ᶠ D:ℝ in atTop,∀ {p k n:ℕ} (J:Finset (Fin p)) (j:Fin k→Fin p) (sgn a t:Vec k) (H:ℝ),
    let h:ℝ:=(sqrt n)⁻¹
    let τ:=(D*paperX n p)⁻¹
    let U:=loadingN j sgn h
    let V:=affineLoads (loadingS j h) t
    0<n → 0<p → tailScale n p q≤exp (1-D) → (J.card:ℝ)≤C*D → (k:ℝ)≤C*D →
    0≤H → H≤C*sqrt (ell p)*sqrt D → (∀i,|t i|≤H) → (∀i,|sgn i|≤1) →
    (∑i,a i^2)≤(C*sqrt k*(1+H))^2 →
    ρ₀+2*exp (2*exponentBound J τ (arraySource a U) (arraySource a V))*
      firstMomentBound J M (arraySource a U) (arraySource a V)+2*(J.card*(M/τ^q))≤ρ := by
  let F:=C*C*(1+C)+C
  let A:=1+C+F+F*C
  have C0:0≤C:=by linarith
  have f0:0≤F:=by dsimp [F];positivity
  have FC0:=mul_nonneg f0 C0
  have A0:0≤A:=by dsimp [A];positivity
  have q0:0<q:=by linarith
  have γ:0<1/(2*q):=by positivity
  filter_upwards [uniform_contour_budget A0 hm γ (by linarith : 1≤q) gap,
    manuscript_cutoff_growth q0,eventually_ge_atTop (1:ℝ)] with D budget growth d1
  intro p k n J j sgn a t H h τ U V hn hp tail jc kc H0 Hb ht sg aa
  let y:=sqrt D
  let x:=sqrt (ell p)
  have el:1≤ell p:=by dsimp [ell];linarith [Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have y1:1≤y:=Real.one_le_sqrt.mpr d1
  have x1:1≤x:=Real.one_le_sqrt.mpr el
  have yp:0<y:=by linarith
  have xp:0<x:=by linarith
  have hpos:0<h:=inv_pos.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have y2:y^2=D:=Real.sq_sqrt (by linarith)
  have px:paperX n p=h*x:=by dsimp [x,paperX,h];ring
  have tau:τ=(y^2*(h*x))⁻¹:=by rw [y2,←px]
  have tx:0<paperX n p:=by rw [px];positivity
  obtain ⟨z,bn,_⟩:=retained_tilt_sources J j sgn a t sg y1 x1 C1 H0 hpos.le
    (y2.symm ▸ kc) Hb ht aa
  apply budget J (arraySource a U) (arraySource a V) τ
  · convert growth n (paperX n p) (by exact_mod_cast hn) tx
      ((population_tail_identity hn hp q).symm ▸ tail) using 2 <;> ring
  · exact jc.trans (mul_le_mul_of_nonneg_right (by dsimp [A];linarith : C≤A) (by linarith))
  · have e:=mul_le_mul_of_nonneg_left z (show 0≤τ by rw [tau];positivity)
    apply e.trans
    rw [tau]
    calc
      _=F*y:=by field_simp;ring
      _≤A*sqrt D:=mul_le_mul_of_nonneg_right (by dsimp [A];linarith) yp.le
  · have e:=mul_le_mul_of_nonneg_left bn (sq_nonneg τ)
    apply e.trans
    rw [tau]
    calc
      _=F*C/2:=by field_simp;ring
      _≤A:=by exact (half_le_self FC0).trans (le_add_of_nonneg_left (by positivity : 0≤1+C+F))
end SelfNormalized.CutProjection
end
end
