import SixthScatterDeviation
import SixthFittedPrice
import RetainedSixthBudget
import CubePhysicalMarks
import RawCubeMomentBudget
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments EmpiricalOrdinary EmpiricalCube OrdinaryCLT EmpiricalTwoBands TrueBoundedComponent BootstrapInterpolation CubeTensorMoments

def radialSample {p n}(x:Rows n p)(r:ℕ):ℝ:=(n:ℝ)⁻¹*∑i,‖x i‖^r
theorem radialSample_nonneg {p n}(x:Rows n p)(r:ℕ):0≤radialSample x r:=by unfold radialSample;positivity

theorem weighted_sample_moments {p n:ℕ}[NeZero n](x:Rows n p)(h:ℝ)(scale:(n:ℝ)*h^2=1):
    (h*radialSample x 3)^4≤(radialSample x 2)^3*radialSample x 6/(n:ℝ)^2 ∧
    (h^2*radialSample x 4)^2≤radialSample x 2*radialSample x 6/(n:ℝ)^2:=by
  let W:=fun i:Fin n=>‖x i‖
  have id(k:ℕ):(∫i,W i^k ∂indexLaw n)=radialSample x k:=index_real n _
  have t:=four_cubic_moments (indexLaw n) W (fun i=>norm_nonneg _) (fun _ _=>Integrable.of_finite)
  have v:=(retained_interpolation (indexLaw n) W (fun i=>norm_nonneg _) (fun _ _=>Integrable.of_finite)).1
  simp only [id] at t v
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have h4:n^2*h^4=(1:ℝ):=by convert congrArg (fun y:ℝ=>y^2) scale using 1 <;>ring
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos np)]
    calc _ = (n^2*h^4)*(radialSample x 3)^4:=by ring
         _ ≤ _:=by rwa [h4,one_mul]
  · rw [le_div_iff₀ (sq_pos_of_pos np)]
    calc _ = (n^2*h^4)*(radialSample x 4)^2:=by ring
         _ ≤ _:=by rwa [h4,one_mul]

theorem weighted_sample_entries {p n:ℕ}[NeZero n](x:Rows n p){h:ℝ}(hp:0≤h)(scale:(n:ℝ)*h^2=1):
    (∀a b c,|V₃ h x a b c| ≤ h*radialSample x 3) ∧
    (∀a b c d,|V₄ h x a b c d| ≤ h^2*radialSample x 4):=by
  have h2:h^2=(n:ℝ)⁻¹:=eq_inv_of_mul_eq_one_right scale
  constructor
  · intro a b c
    have u:|∑i,x i a*x i b*x i c|≤∑i,‖x i‖^3:=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum _)
      intro i _;simp only [abs_mul,pow_succ,pow_zero,one_mul]
      exact mul_le_mul (mul_le_mul (abs_coord _ _) (abs_coord _ _) (abs_nonneg _) (norm_nonneg _)) (abs_coord _ _) (abs_nonneg _) (by positivity)
    unfold V₃ radialSample
    rw [abs_mul,abs_of_nonneg (pow_nonneg hp _),←h2]
    exact (mul_le_mul_of_nonneg_left u (pow_nonneg hp 3)).trans_eq (by ring)
  · intro a b c d
    have u:|∑i,x i a*x i b*x i c*x i d|≤∑i,‖x i‖^4:=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum _)
      intro i _;simp only [abs_mul,pow_succ,pow_zero,one_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul (abs_coord _ _) (abs_coord _ _) (abs_nonneg _) (norm_nonneg _)) (abs_coord _ _) (abs_nonneg _) (by positivity)) (abs_coord _ _) (abs_nonneg _) (by positivity)
    unfold V₄ radialSample
    rw [abs_mul,abs_of_nonneg (pow_nonneg hp _),←h2]
    exact (mul_le_mul_of_nonneg_left u (pow_nonneg hp 4)).trans_eq (by ring)

theorem sample_second_from_diag {n p:ℕ}[NeZero n](x:Rows n p)(u:ℝ)
    (bd:∀j:Fin p,ravg (fun y:Vec p=>y j*y j) x ≤ u):radialSample x 2≤p*u:=by
  unfold radialSample
  calc (n:ℝ)⁻¹*∑i,‖x i‖^2≤(n:ℝ)⁻¹*∑i,∑j,(x i j)^2:=mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>radial_sq _)) (by positivity)
       _ =∑j,ravg (fun y:Vec p=>y j*y j) x:=by rw [Finset.sum_comm,Finset.mul_sum];simp only [ravg,pow_two]
       _ ≤ ∑_j:Fin p,u:=sum_le_sum (fun j _=>bd j)
       _ = _:=by simp
/-- Simultaneous localization of all the physical marks of the empirical
cube. No good event is required to bound the unscaled third/fourth moments
by a fixed number, which would lose the uniform sixth-moment endpoint. -/
theorem sixth_full_mark_event {p:ℕ}[NeZero p]{D δ:ℝ}(dp:0<D)(ep:0<δ):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    (∀ᵐy ∂(P:Measure (Vec p)),‖y‖≤D*sqrt n)→∃E:Set (Rows n p),
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real E≤C*(1+M)/(n:ℝ)^2 ∧
    ∀x∉E, let h:=(sqrt (n:ℝ))⁻¹;
           (∀j,|ravg (scatterTest j) x-∫z,scatterTest j z ∂(P:Measure (Vec p))|≤δ) ∧
           (∀a b c,|V₃ h x a b c|≤δ) ∧ (∀a b c d,|V₄ h x a b c d|≤δ):=by
  obtain ⟨B,bp,low⟩:=sixth_scatter_event (p:=p) dp ep
  let S:ℝ:=p*(1+δ)
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have sp:0<S:=by dsimp [S];positivity
  let τ:=min (δ^4/S^3) (δ^2/S)
  have tp:0<τ:=lt_min (by positivity) (by positivity)
  refine ⟨B+(p:ℝ)/τ,by positivity,?_⟩
  intro n _ P M mp std mom supp
  let μ:=(P:Measure (Vec p))
  let Q:=Measure.pi (fun _:Fin n=>μ)
  let h:=(sqrt (n:ℝ))⁻¹
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have sc:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  obtain ⟨A,ap,ag⟩:=low n P mp std mom supp
  let J:={x:Rows n p|τ*n^2≤radialSample x 6}
  have ⟨integ,b⟩:=rowSixth_integral (n:=n) P mom
  have ji:Integrable (fun x:Rows n p=>radialSample x 6) Q:=by
    convert integ.const_mul ((4096:ℝ)⁻¹) using 1
    funext x;dsimp only [radialSample,rowSixth];ring
  have jb:(∫x:Rows n p,radialSample x 6 ∂Q)≤p*M:=by
    change (∫x:Rows n p,4096*radialSample x 6 ∂Q)≤_ at b
    rw [integral_const_mul] at b;linarith only [b]
  have ta:0<τ*n^2:=by positivity
  have mk:=mul_meas_ge_le_integral_of_nonneg (μ:=Q) (f:=fun x:Rows n p=>radialSample x 6) (ae_of_all _ (fun _=>radialSample_nonneg ..)) ji (τ*n^2)
  have mk':Q.real J≤p*M/(τ*n^2):=(le_div_iff₀ ta).mpr (by linarith only [mk,jb])
  refine ⟨A∪J,(measureReal_union_le ..).trans ((add_le_add ap mk').trans ?_),?_⟩
  · rw [div_mul_eq_div_div,←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e:(p:ℝ)*M/τ=((p:ℝ)/τ)*M:=by ring
    rw [e];nlinarith only [show 0≤(p:ℝ)/τ by positivity]
  intro x good
  have base:=ag x (fun z=>good (Or.inl z))
  have cut:radialSample x 6≤τ*n^2:=le_of_lt (lt_of_not_ge (fun z=>good (Or.inr z)))
  have ds:radialSample x 2≤S:=sample_second_from_diag x (1+δ) (fun j=>by
    have d:=base (Sum.inr (j,j));change |ravg (fun y:Vec p=>y j*y j) x-correl P j j|≤δ at d
    rw [(std j).2] at d;linarith only [(abs_le.mp d).2])
  have ⟨w₃,w₄⟩:=weighted_sample_moments x h sc
  have ⟨e₃,e₄⟩:=weighted_sample_entries x hp.le sc
  have cmp:radialSample x 6/(n:ℝ)^2≤τ:=(div_le_iff₀ (sq_pos_of_pos np)).mpr cut
  have b₃:(h*radialSample x 3)^4≤δ^4:=by
    rw [mul_div_assoc] at w₃
    apply w₃.trans ((mul_le_mul (pow_le_pow_left₀ (radialSample_nonneg ..) ds 3) cmp (div_nonneg (radialSample_nonneg x 6) (sq_nonneg _)) (by positivity)).trans ?_)
    exact (mul_le_mul_of_nonneg_left (min_le_left ..) (pow_nonneg sp.le 3)).trans_eq (by field_simp [sp.ne'])
  have b₄:(h^2*radialSample x 4)^2≤δ^2:=by
    rw [mul_div_assoc] at w₄
    apply w₄.trans ((mul_le_mul ds cmp (div_nonneg (radialSample_nonneg x 6) (sq_nonneg _)) sp.le).trans ?_)
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) sp.le).trans_eq (by field_simp [sp.ne'])
  exact ⟨base,fun a b c=>(e₃ a b c).trans (le_of_pow_le_pow_left₀ (by decide:4≠0) ep.le b₃),
    fun a b c d=>(e₄ a b c d).trans (le_of_pow_le_pow_left₀ (by decide:2≠0) ep.le b₄)⟩
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.sixth_full_mark_event
