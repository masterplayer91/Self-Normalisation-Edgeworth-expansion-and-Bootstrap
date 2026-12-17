import PriceScale
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil covariance_precision_bounds)

def gram {p:ℕ}(A:M p):M p:=A*A.transpose

theorem sym_gram {p:ℕ}(A:M p)(i j:Fin p):gram A i j=gram A j i:=by simp [gram,Matrix.mul_apply,mul_comm]

theorem factorBox_asLaw {p:ℕ}(A:M p)(I:Fin p→Set ℝ)(m:∀i,MeasurableSet (I i))(u:Vec p):
  factorBox A I u=(factorLaw A).real {x|∀i,x i+u i∈I i}:=by
  have h:MeasurableSet {x:Vec p|∀i,x i+u i∈I i}:=by
    exact MeasurableSet.iInter (fun i=>((measurable_pi_apply i).add_const (u i)) (m i)) |>.congr (by ext;simp)
  rw [factorLaw,map_measureReal_apply (by unfold Matrix.mulVec dotProduct;fun_prop:Measurable A.mulVec) h];rfl

/-- A covariance Lipschitz bound for actual rectangle probabilities, uniform in
all translations and boundaries and allowing unequal marginal variances. -/
theorem uniform_cov_box (p:ℕ){κ K:ℝ}(kp:0<κ)(Kp:0<K):
  ∃c:ℝ,0≤c ∧ ∀(A D:M p),spectrum (gram A) κ K → spectrum (gram D) κ K →
  ∀ε:ℝ,0≤ε → (∀i j,|(gram D) i j-(gram A) i j|≤ε) →
  ∀I:Fin p→Set ℝ,(∀i,MeasurableSet (I i)) → ∀u,|factorBox A I u-factorBox D I u|≤c*ε:=by
  let T:=(p:ℝ)^2*κ⁻¹^2
  let c:=4*mass p (K⁻¹/2)/(K⁻¹*mass p κ⁻¹)
  have tp:0≤T:=by dsimp [T];positivity
  have cp:0≤c:=by dsimp [c];have a:=mass_pos p (half_pos (inv_pos.mpr Kp));have b:=mass_pos p (inv_pos.mpr kp); positivity
  refine ⟨c*T,mul_nonneg cp tp,?_⟩;intro A D sa sd ε ep h I m u
  have inv(Q:M p)(sq:spectrum (gram Q) κ K):=
    covariance_precision_bounds (gram Q) (sym_gram Q) kp Kp (fun z=>(sq z).1) (fun z=>(sq z).2)
  obtain ⟨ia,_,la,ha⟩:=inv A sa
  obtain ⟨id,_,ld,_⟩:=inv D sd
  have iv:=inverse_perturb (gram A) (gram D) (gram A)⁻¹ (gram D)⁻¹ (sym_gram A) ia id kp ep
     (fun z=>(sa z).1) (fun z=>(sd z).1) h
  let S: Set (Vec p):={x|∀i,x i+u i∈I i}
  have hm:MeasurableSet S:=MeasurableSet.iInter (fun i=>((measurable_pi_apply i).add_const (u i)) (m i)) |>.congr (by ext;simp [S])
  have v:=gaussian_event_variation A D (gram A)⁻¹ (gram D)⁻¹ ia id (inv_pos.mpr Kp) (inv_pos.mpr kp) (mul_nonneg tp ep) la ld ha iv S hm
  rw [factorBox_asLaw A I m u,factorBox_asLaw D I m u]
  exact v.trans_eq (by change c*(T*ε)=(c*T)*ε;ring)

theorem entry_form {p:ℕ}(A:M p){δ:ℝ}(h:∀i j,|A i j|≤δ)(z:Vec p):
    |bil A z z|≤((p:ℝ)^2*δ)*qsize z:=by
  have prod(i j:Fin p): |z i| * |z j|≤qsize z:=by
    have i0:(z i)^2≤qsize z:=Finset.single_le_sum (fun l (_:l∈Finset.univ)=>sq_nonneg (z l)) (Finset.mem_univ i)
    have j0:(z j)^2≤qsize z:=Finset.single_le_sum (fun l (_:l∈Finset.univ)=>sq_nonneg (z l)) (Finset.mem_univ j)
    nlinarith only [sq_nonneg (|z i|-|z j|),sq_abs (z i),sq_abs (z j),i0,j0]
  unfold bil;simp only [←mul_assoc]
  calc _ ≤ ∑i,∑j,|z i*A i j*z j|:= (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs ..))
       _ ≤ ∑_:Fin p,∑_:Fin p,δ*qsize z:=by
         apply Finset.sum_le_sum;intro i _;apply Finset.sum_le_sum;intro j _;rw [abs_mul,abs_mul,mul_right_comm,mul_comm (|z i| * |z j|)]
         exact mul_le_mul (h i j) (prod i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (h i j))
       _=_:=by simp;ring

/-- Uniform spectral bounds in a neighborhood follow from continuity of covariance
entries and the spectral condition at the expansion point. -/
theorem local_spectrum {p:ℕ}(R:ℝ→M p){κ K:ℝ}(kp:0<κ)(s0:spectrum (R 0) κ K)
    (mc:∀i j,ContinuousAt (fun t=>R t i j) 0):
    ∀ᶠ t in 𝓝 (0:ℝ),spectrum (R t) (κ/2) (K+κ/2):=by
  let δ:=κ/(2*(1+(p:ℝ)^2))
  have dp:0<δ:=by dsimp [δ];positivity
  have budget:(p:ℝ)^2*δ≤κ/2:=by dsimp [δ];rw [←mul_div_assoc];apply (div_le_iff₀ (by positivity)).2; nlinarith only [kp]
  have h:∀ᶠt in 𝓝 (0:ℝ),∀i j,|R t i j-R 0 i j|<δ:=by
    apply eventually_all.mpr;intro i;apply eventually_all.mpr;intro j
    simpa [Metric.mem_ball,Real.dist_eq] using (mc i j).tendsto.eventually (Metric.ball_mem_nhds (R 0 i j) dp)
  filter_upwards [h] with t ht
  intro z
  have v:=entry_form (R t-R 0) (fun i j=>(ht i j).le) z
  have eq:bil (R t-R 0) z z=bil (R t) z z-bil (R 0) z z:=by simp [bil,Matrix.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [eq] at v
  have vv:=(abs_le.mp (v.trans (mul_le_mul_of_nonneg_right budget (Finset.sum_nonneg (fun i _=>sq_nonneg (z i))))))
  constructor <;>nlinarith only [vv.1,vv.2,(s0 z).1,(s0 z).2]

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.uniform_cov_box
#print axioms SelfNormalized.EmpiricalPrice.local_spectrum
