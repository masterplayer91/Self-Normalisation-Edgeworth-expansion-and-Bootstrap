import PackedReferenceMatch
import PrimitiveBudget
open MeasureTheory ProbabilityTheory Real Set Finset MvPolynomial
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir BootstrapInterpolation EmpiricalCalibration GaussianReference ShiftedInversion
open PolynomialBandShift (Frame features deg)

theorem degree_feature_abs {p k}(F:Frame p k 4)(i:Fin k)(x:Vec p):|features F i x|≤‖x‖^(deg (F.ex i)):=by
  rw [features,eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun j=>pow_zero _)]
  rw [Finset.abs_prod]
  calc _ ≤ ∏j,‖x‖^(F.ex i j):=Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun j _=>by
         rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j) _)
       _ = _:=by rw [Finset.prod_pow_eq_pow_sum,show deg (F.ex i)=∑j,(F.ex i) j from Finsupp.sum_fintype _ _ (fun _=>rfl)]

theorem part_radius {p k}(F:Frame p k 4)(d:ℕ){h:ℝ}(hp:0≤h)(x:Vec p):
    ‖part F d h x‖≤sqrt k*(h*‖x‖)^d:=by
  apply (sup_bounds (part F d h x)).2.trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (pow_nonneg (mul_nonneg hp (norm_nonneg _)) _)).2
  intro i
  change |if deg (F.ex i)=d then h^d*features F i x else 0|≤_
  split_ifs with e
  · rw [mul_pow,abs_mul,abs_of_nonneg (pow_nonneg hp _)]
    exact mul_le_mul_of_nonneg_left (e ▸ degree_feature_abs F i x) (pow_nonneg hp _)
  · rw [abs_zero];positivity

theorem native_cost_object {p k}(F:Frame p k 4)(D:ℝ)(dp:0≤D):
    ∃C:ℝ,0≤C ∧ ∀P:RowLaw p,∀A:Matrix (Fin p) (Fin p) ℝ,∀h:ℝ,0≤h→∀z:Vec p×Vec p,
    h*‖z.1‖≤D→(nativePair F P h A).J true z≤C*(h*‖z.1‖)^3:=by
  let c:=1+sqrt k*(1+D)
  have c1:1≤c:=by dsimp [c];nlinarith only [sqrt_nonneg (k:ℝ),mul_nonneg (sqrt_nonneg (k:ℝ)) dp]
  have c0:0≤c:=zero_le_one.trans c1
  have cl:sqrt k≤c:=by dsimp [c];nlinarith only [mul_nonneg (sqrt_nonneg (k:ℝ)) dp]
  let K:=c*D
  let Z:=1+(1+K)*(2+K+K^2)+(1+K+K^2)^3
  have k0:0≤K:=mul_nonneg c0 dp
  have z0:0≤Z:=by dsimp [Z];positivity
  refine ⟨Z*c^3,by positivity,?_⟩
  intro P A h hp z cap
  let t:=h*‖z.1‖
  have tp:0≤t:=mul_nonneg hp (norm_nonneg _)
  have cc:c≤c^2:=by nlinarith only [c1,sq_nonneg (c-1)]
  have cc3:c≤c^3:=by exact (by simpa using pow_le_pow_right₀ c1 (by decide:1≤3))
  have e:(nativePair F P h A).J true z=primitiveCost (part F 1 h z.1) (part F 2 h z.1) (part F 3 h z.1+part F 4 h z.1):=by
    change primitiveCost (∑i,z.1 i • basisOne F h i) (∑i,∑j,(z.1 i*z.1 j) • basisTwo F h i j) _=_
    rw [basis_one_coordinates,basis_two_coordinates];rfl
  rw [e]
  apply (primitive_cost_truncated _ _ _ (mul_nonneg c0 tp) (mul_le_mul_of_nonneg_left cap c0) ?_ ?_ ?_).trans_eq (by dsimp [Z,K,t];ring)
  · simpa only [pow_one] using (part_radius F 1 hp z.1).trans (mul_le_mul_of_nonneg_right cl (pow_nonneg tp 1))
  · rw [mul_pow];exact (part_radius F 2 hp z.1).trans (mul_le_mul_of_nonneg_right (cl.trans cc) (sq_nonneg t))
  · apply (norm_add_le ..).trans ((add_le_add (part_radius F 3 hp z.1) (part_radius F 4 hp z.1)).trans ?_)
    have tb:=mul_le_mul_of_nonneg_left cap (mul_nonneg (sqrt_nonneg (k:ℝ)) (pow_nonneg tp 3))
    have c3:sqrt k*(1+D)≤c^3:=(by dsimp [c];linarith : sqrt k*(1+D)≤c).trans cc3
    have fac:=mul_le_mul_of_nonneg_right c3 (pow_nonneg tp 3)
    change sqrt k*t^3+sqrt k*t^4≤(c*t)^3;dsimp only [t] at *;nlinarith only [tb,fac]

theorem ref_scatter_entry {p k}(F:Frame p k 4)(P:RowLaw p)(h:ℝ)(l:Fin k):
    referenceScatter F P h l=if d:deg (F.ex l)=2 then h^2*correl P (pairOf F l d).1 (pairOf F l d).2 else 0:=by
  change (EuclideanSpace.proj (𝕜:=ℝ) l) (∑i,∑j,correl P i j • basisTwo F h i j)=_
  simp only [map_sum,map_smul,smul_eq_mul]
  change (∑i,∑j,correl P i j*(if d:deg (F.ex l)=2 then if pairOf F l d=(i,j) then h^2 else 0 else 0))=_
  by_cases d:deg (F.ex l)=2 <;> simp [d,Prod.ext_iff,ite_and,apply_ite,mul_comm]

theorem reference_low_zero {p k}(F:Frame p k 4)(P:RowLaw p)(h:ℝ):lowGet F (referenceScatter F P h)=0:=by
  ext j;change referenceScatter F P h (packedLin F j)=0
  rw [ref_scatter_entry];simp [packed_linear_degree F j]

theorem gram_bounds {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(dg:∀i,(A*A.transpose) i i=1):
    (∀i j,|A i j|≤1) ∧ (∀i j,|(A*A.transpose) i j|≤1) ∧ ∀y:Vec p,‖A.mulVec y‖≤p*‖y‖:=by
  have row(i:Fin p):(∑l,A i l^2)=1:=by simpa only [Matrix.mul_apply,Matrix.transpose_apply,←pow_two] using dg i
  have aa(i j:Fin p):|A i j|≤1:=by
    have t: (A i j)^2≤1:=(single_le_sum (fun l _=>sq_nonneg (A i l)) (mem_univ j)).trans_eq (row i)
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs,one_pow] using t)
  refine ⟨aa,?_,?_⟩
  · intro i j;have t:=Finset.sum_mul_sq_le_sq_mul_sq univ (A i) (A j)
    rw [row,row,mul_one] at t
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,sq_abs,one_pow] using t
  · intro y;apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤(p:ℝ)*‖y‖)).2;intro i
    change |∑j,A i j*y j|≤_
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc ∑j,|A i j*y j|≤∑_j:Fin p,1*‖y‖:=sum_le_sum (fun j _=>by rw [abs_mul];exact mul_le_mul (aa i j) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y j) (abs_nonneg _) zero_le_one)
         _ = _:=by simp

theorem native_cost_reference {p k}(F:Frame p k 4):
    ∃C:ℝ,0≤C ∧ ∀P:RowLaw p,standardRows P→∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→
    ∀h:ℝ,0≤h→h≤1→∀z:Vec p×Vec p,(nativePair F P h A).J false z≤C*h^3*(1+‖z.2‖)^3:=by
  let L:=1+sqrt k*(1+(p:ℝ))
  have Ladd:0≤sqrt (k:ℝ)*(1+(p:ℝ)):=by positivity
  have lp:1≤L:=by dsimp [L];linarith only [Ladd]
  have l0:0≤L:=zero_le_one.trans lp
  have l1:sqrt k≤L:=by dsimp [L];nlinarith only [mul_nonneg (sqrt_nonneg (k:ℝ)) (Nat.cast_nonneg p)]
  have l2:sqrt k*p≤L:=by dsimp [L];nlinarith only [sqrt_nonneg (k:ℝ)]
  refine ⟨20*L^3,by positivity,?_⟩
  intro P std A fac h hp h1 z
  have gb:=gram_bounds A (fun i=>by rw [fac];exact (std i).2)
  let u:=(nativePair F P h A).u false z
  let s:=(nativePair F P h A).s false z
  let w:=1+‖z.2‖
  have w1:1≤w:=by dsimp [w];linarith only [norm_nonneg z.2]
  have w0:0≤w:=zero_le_one.trans w1
  have uu:u=part F 1 h (A.mulVec z.2):=by
    change (∑i,gaussLin (A i) z.2 • basisOne F h i)=_
    simpa [gaussLin,Occupancy.aff,Matrix.mulVec,dotProduct] using basis_one_coordinates F h (A.mulVec z.2)
  have ss:s=referenceScatter F P h:=by
    have e:=native_reference_coordinates F P A h z
    change u+s+0=_ at e
    have uLow:u=lowPut F (h • A.mulVec z.2):=by rw [uu,←basis_one_coordinates,one_as_injection]
    rw [add_zero,uLow] at e;exact add_left_cancel e
  have ub:‖u‖≤h*L*w:=by
    rw [uu];have b:=(part_radius F 1 hp (A.mulVec z.2)).trans (mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left (gb.2.2 z.2) hp) (sqrt_nonneg (k:ℝ)))
    have t:=mul_le_mul_of_nonneg_right l2 (mul_nonneg hp (norm_nonneg z.2))
    dsimp only [w];simp only [pow_one] at b;nlinarith only [b,t,mul_nonneg hp l0]
  have sb:‖s‖≤h^2*L:=by
    rw [ss];apply (sup_bounds (referenceScatter F P h)).2.trans
    apply (mul_le_mul_of_nonneg_left _ (sqrt_nonneg (k:ℝ))).trans (show sqrt k*h^2≤h^2*L by nlinarith only [mul_le_mul_of_nonneg_right l1 (sq_nonneg h)])
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg h)).2;intro j
    change |referenceScatter F P h j|≤_;rw [ref_scatter_entry];split_ifs with dj
    · rw [abs_mul,abs_of_nonneg (sq_nonneg _)];have k:=gb.2.1 (pairOf F j dj).1 (pairOf F j dj).2;rw [fac] at k;simpa only [mul_one] using mul_le_mul_of_nonneg_left k (sq_nonneg h)
    · rw [abs_zero];exact sq_nonneg _
  have hb:h^2≤h:=by nlinarith only [mul_nonneg hp (sub_nonneg.mpr h1)]
  have sb':‖s‖≤h*L*w:=sb.trans ((mul_le_mul_of_nonneg_right hb l0).trans (le_mul_of_one_le_right (mul_nonneg hp l0) w1))
  have rb:‖u+s‖≤2*(h*L*w):=(norm_add_le ..).trans (by linarith only [ub,sb'])
  have cb:=pow_le_pow_left₀ (norm_nonneg _) rb 3
  have ab:=mul_le_mul sb (add_le_add rb ub) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (sq_nonneg _) l0)
  have L2:L^2≤L^3:=pow_le_pow_right₀ lp (by decide:2≤3)
  have W3:w≤w^3:=by simpa using pow_le_pow_right₀ w1 (by decide:1≤3)
  have price:=mul_le_mul_of_nonneg_left (mul_le_mul L2 W3 w0 (pow_nonneg l0 3)) (pow_nonneg hp 3)
  change primitiveCost u s 0≤_
  simp only [primitiveCost,add_zero,norm_zero,zero_add]
  change _≤20*L^3*h^3*w^3
  nlinarith only [ab,cb,price,mul_nonneg (mul_nonneg (pow_nonneg l0 3) (pow_nonneg hp 3)) (pow_nonneg w0 3)]

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_cost_reference
