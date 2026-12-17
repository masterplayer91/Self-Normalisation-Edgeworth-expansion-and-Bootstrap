import FixedDesmoothing

noncomputable section
namespace SelfNormalized.FixedDimension
open MeasureTheory ProbabilityTheory Real Filter Finset
open ShiftedInversion
open scoped BigOperators Topology

/-- With polynomial bandwidth n^-10 the signed-face cost is O(n^-1), even
under the coarse frozen density norm bound ‖g‖₂ ≤ V n. -/
theorem fixed_noise_rates (p m:ℕ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀(P G:Measure (V p))[IsProbabilityMeasure P][IsProbabilityMeasure G],
      ∀(g:V p→ℝ)(t:V p)(s:Fin p→Bool){β H U W:ℝ},(n:ℝ)⁻¹≤β→0≤H→0≤U→0≤W→
      H≤1+∑j,t j→0≤∑j,t j→(∀j,G.map (fun x=>x j)=gaussianReal 0 1)→Measurable g→
      MemLp g 2 G→sqrt (∫x,(g x)^2 ∂G)≤W*n→
      Integrable (fun x=>exp (ShiftedInversion.dot 1 x)) P→
      Integrable (fun x=>g x*exp (ShiftedInversion.dot 1 x)) G→
      let σ:=(n:ℝ)^(-10:ℝ)
      (sqrt (2*π)*σ)⁻¹^p*(∫z,‖transform P (fun _=>1) id 1 (σ⁻¹ • z)-transform G g id 1 (σ⁻¹ • z)‖ ∂freq p)≤U*β*H^m→
      |P.real (ProjectedSandwich.event s t)-∫x in ProjectedSandwich.event s t,g x ∂G|≤C*(1+U+W)*β:=by
  let Vc:=sqrt ((p:ℝ)*(4*(sqrt (2*π))⁻¹))
  let D:=exp ((p:ℝ)/2)*(2:ℝ)^m*((m.factorial:ℝ)*exp 1)
  have vn:0≤Vc:=sqrt_nonneg _
  have dn:0≤D:=by dsimp [D];positivity
  let C:=1+D+p+(Vc+p)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  have cv:Tendsto (fun n:ℕ=>(p:ℝ)*(n:ℝ)^(-4:ℝ)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=(p:ℝ))).mul ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [cv.eventually_lt_const (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop 1] with n kd n1
  intro P G _ _ g t s β H U W bLo h0 u0 w0 hcharge sum0 gm hm hg l2 ip ig σ fourier
  let d:=(n:ℝ)^(-4:ℝ)
  have nn:1≤(n:ℝ):=by exact_mod_cast n1
  have np:0<(n:ℝ):=by linarith
  have dp:0<d:=rpow_pos_of_pos np _
  have sp:0<σ:=rpow_pos_of_pos np _
  have β0:0≤β:=(inv_nonneg.mpr np.le).trans bLo
  have s1:σ≤1:=rpow_le_one_of_one_le_of_nonpos nn (by norm_num)
  let Z:=(n:ℝ)^(-2:ℝ)
  have Zn:0≤Z:=rpow_nonneg np.le _
  have ve:(p:ℝ)*σ^2/d^2≤p*Z:=by
    rw [mul_div_assoc];apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
    dsimp only [σ,d,Z];rw [←rpow_mul_natCast np.le,←rpow_mul_natCast np.le,←rpow_sub np]
    apply rpow_le_rpow_of_exponent_le nn;norm_num
  have cutoff: sqrt ((p:ℝ)*(4*(sqrt (2*π))⁻¹*d))=Vc*Z:=by
    dsimp only [Vc,Z,d];rw [←mul_assoc,sqrt_mul (by positivity),sqrt_eq_rpow ((n:ℝ)^(-4:ℝ)),←rpow_mul np.le];norm_num
  have zβ:Z≤β:=by
    apply le_trans _ bLo;rw [←rpow_neg_one];apply rpow_le_rpow_of_exponent_le nn;norm_num
  have znβ:(n:ℝ)*Z≤β:=by
    apply le_trans _ bLo;dsimp only [Z];rw [show (n:ℝ)*(n:ℝ)^(-2:ℝ)=(n:ℝ)^((1:ℝ)+ -2) by rw [rpow_add np,rpow_one]]
    norm_num [Real.rpow_neg_one]
  have ex:exp (σ^2*p/2)≤exp ((p:ℝ)/2):=exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ sp.le s1 : σ^2≤1) (Nat.cast_nonneg p)])
  have fst:exp (σ^2*p/2)*(2^m*(U*β))*((m.factorial:ℝ)*exp 1)≤D*U*β:=by
    calc _≤exp ((p:ℝ)/2)*(2^m*(U*β))*((m.factorial:ℝ)*exp 1):=by gcongr
         _=_:=by dsimp [D];ring
  have face:sqrt (∫x,(g x)^2 ∂G)*(sqrt ((p:ℝ)*(4*(sqrt (2*π))⁻¹*d))+((p:ℝ)*σ^2/d^2))≤W*(Vc+p)*β:=by
    rw [cutoff];calc _≤(W*n)*(Vc*Z+p*Z):=mul_le_mul l2 (add_le_add_left ve _) (by positivity) (by positivity)
                  _=W*(Vc+p)*(n*Z):=by ring
                  _≤_:=mul_le_mul_of_nonneg_left znβ (by positivity)
  have de:=fixed_desmooth P G gm g hm hg t s m dp sp h0 hcharge sum0 (mul_nonneg u0 β0) kd.le ip ig fourier
  apply de.trans ((add_le_add (add_le_add fst (ve.trans (mul_le_mul_of_nonneg_left zβ (Nat.cast_nonneg p)))) face).trans ?_)
  rw [←add_mul,←add_mul];apply mul_le_mul_of_nonneg_right _ β0
  have u:D*U≤D*(1+U+W):=mul_le_mul_of_nonneg_left (by linarith) dn
  have w:W*(Vc+p)≤(Vc+p)*(1+U+W):=by rw [mul_comm W];gcongr <;> linarith only [u0]
  have p':(p:ℝ)≤p*(1+U+W):=le_mul_of_one_le_right (Nat.cast_nonneg p) (by linarith)
  dsimp [C];nlinarith only [u,w,p',show 0≤1+U+W by positivity]
end SelfNormalized.FixedDimension
