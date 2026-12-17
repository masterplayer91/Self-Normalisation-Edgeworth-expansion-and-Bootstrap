import SixthPrograms
import ProductSixthEnvelope
import CubeTensorMoments
open MeasureTheory Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeTensorMoments EmpiricalEndpoint EmpiricalReservoir EmpiricalMoments BootstrapInterpolation

/-- Bounds for the actual entries, including mixed entries, at the square-root
sixth-moment price needed before division by n. -/
theorem tensor_root_prices {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(mp:0≤M)
    (st:standardRows P)(mom:momentBound P 6 M):
    (∀i,|moment P 4 i|≤p*sqrt (1+M)) ∧
    (∀i j,|moment P 3 i*moment P 3 j|≤(p:ℝ)^2*sqrt (1+M)):=by
  let μ:Measure (Vec p):=P
  let m:=fun k:ℕ=>∫x:Vec p,‖x‖^k ∂μ
  have I2:=norm_moment P (by norm_num:0≤(2:ℝ)) (variance_one_budget P st)
  have I6:=norm_moment P (by norm_num:0≤(6:ℝ)) mom
  simp only [Real.rpow_two,mul_one,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at I2 I6
  have im(k:ℕ)(hk:k≤6):Integrable (fun x:Vec p=>‖x‖^k) μ:=by
    have bb:Integrable (fun x:Vec p=>1+‖x‖^6) μ:=(integrable_const (1:ℝ)).add I6.1
    apply bb.mono' ((continuous_norm.pow k).measurable.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg x) _)]
    rcases le_total ‖x‖ 1 with h|h
    · linarith only [pow_le_one₀ (norm_nonneg x) h (n:=k),pow_nonneg (norm_nonneg x) 6]
    · linarith only [pow_le_pow_right₀ h hk]
  have m0(k):0≤m k:=integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _)
  have m2:m 2≤(p:ℝ):=I2.2
  have m6:m 6≤p*M:=I6.2
  have cs(i j:ℕ)(ii:i+i≤6)(jj:j+j≤6)(ij:i+j≤6):m (i+j)^2≤m (i+i)*m (j+j):=by
    have b:=mixed_square μ (fun x=>‖x‖^i) (fun x=>‖x‖^j)
      (by simpa only [←pow_mul,show i*2=i+i by omega] using im (i+i) ii)
      (by simpa only [pow_add] using im (i+j) ij)
      (by simpa only [←pow_mul,show j*2=j+j by omega] using im (j+j) jj)
    simpa only [m,←pow_add,←pow_mul,show i*2=i+i by omega,show j*2=j+j by omega] using b
  have c4:=cs 1 3 (by decide) (by decide) (by decide)
  have c3:=cs 1 2 (by decide) (by decide) (by decide)
  change m 4^2≤m 2*m 6 at c4
  change m 3^2≤m 2*m 4 at c3
  have pp:0≤(p:ℝ):=Nat.cast_nonneg _
  have R:0≤1+M:=by linarith
  have c4':m 4≤p*sqrt (1+M):=by
    apply (sq_le_sq₀ (m0 4) (by positivity:0≤(p:ℝ)*sqrt (1+M))).1
    have us:=mul_le_mul m2 m6 (m0 6) pp
    rw [mul_pow,Real.sq_sqrt R];nlinarith only [c4,us,sq_nonneg (p:ℝ)]
  have bound(k:ℕ)(hk:k≤6)(i:Slots p k):|moment P k i|≤m k:=by
    unfold moment
    apply (abs_integral_le_integral_abs ..).trans
    apply integral_mono (mark_int P mom hk i).abs (im k hk)
    intro x;change |CubeTensorMoments.mark k x i|≤‖x‖^k
    rw [CubeTensorMoments.mark,abs_prod]
    simpa using prod_le_prod (s:=univ) (g:=fun _:Fin k=>‖x‖) (fun _ _=>abs_nonneg _) (fun v _=>norm_le_pi_norm x (i v))
  refine ⟨fun i=>(bound 4 (by decide) i).trans c4',?_⟩
  intro i j;rw [abs_mul]
  calc _ ≤m 3*m 3:=mul_le_mul (bound 3 (by decide) i) (bound 3 (by decide) j) (abs_nonneg _) (m0 3)
       _ ≤m 2*m 4:=by simpa [sq] using c3
       _ ≤(p:ℝ)*(p*sqrt (1+M)):=mul_le_mul m2 c4' (m0 4) pp
       _ = _:=by ring

/-- Central-interval bounds for the value and first derivative of a scalar coefficient. -/
structure LevelJetBound (f:ℝ→ℝ)(η H:ℝ):Prop where
  values : ∀t∈Icc (η/2) (1-η/2), |f t|≤H
  diff : ∀t∈Icc (η/2) (1-η/2), DifferentiableAt ℝ f t
  derivs : ∀t∈Icc (η/2) (1-η/2), |deriv f t|≤H

theorem LevelJetBound.chart {f:ℝ→ℝ}{η H:ℝ}(b:LevelJetBound f η H):ScaledRankChart f η H:=by
  refine ⟨b.values,?_,fun t ht=>(b.diff t ht).continuousAt.continuousWithinAt⟩
  intro s hs t ht
  exact (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx=>(b.diff x hx).hasDerivAt.hasDerivWithinAt) b.derivs ht hs

private theorem add_chart {f g:ℝ→ℝ}{η H K:ℝ}(u:ScaledRankChart f η H)(v:ScaledRankChart g η K):
    ScaledRankChart (fun t=>f t+g t) η (H+K):=by
  refine ⟨fun t ht=>(abs_add_le ..).trans (add_le_add (u.size t ht) (v.size t ht)),?_,u.smooth.add v.smooth⟩
  intro s hs t ht;rw [show f s+g s-(f t+g t)=(f s-f t)+(g s-g t) by ring,add_mul]
  exact (abs_add_le ..).trans (add_le_add (u.variation s hs t ht) (v.variation s hs t ht))

private theorem mul_chart {f:ℝ→ℝ}{η H:ℝ}(u:ScaledRankChart f η H)(w:ℝ):
    ScaledRankChart (fun t=>f t*w) η (H*|w|):=by
  refine ⟨fun t ht=>by rw [abs_mul];exact mul_le_mul_of_nonneg_right (u.size t ht) (abs_nonneg _),?_,u.smooth.mul continuousOn_const⟩
  intro s hs t ht;rw [←sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right (u.variation s hs t ht) (abs_nonneg _)).trans_eq (by ring)

private theorem sum_chart {ι:Type*}[Fintype ι]{f:ι→ℝ→ℝ}{η H:ℝ}(u:∀i,ScaledRankChart (f i) η H):
    ScaledRankChart (fun t=>∑i,f i t) η ((Fintype.card ι:ℝ)*H):=by
  refine ⟨?_,?_,continuousOn_finset_sum _ (fun i _=>(u i).smooth)⟩
  · intro t ht;apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s:=univ) (fun i _=>(u i).size t ht)
  · intro s hs t ht;rw [←sum_sub_distrib];apply (abs_sum_le_sum_abs ..).trans
    simpa [mul_assoc] using sum_le_sum (s:=univ) (fun i _=>(u i).variation s hs t ht)

/-- Dimension constant including all (possibly repeated) tensor indices. The
first term pays the scalar coefficient. -/
def tensorRankConstant (p:ℕ)(H:ℝ):ℝ:=
  H*(1+(Fintype.card (Slots p 4):ℝ)*p + (Fintype.card (Slots p 3):ℝ)^2*(p:ℝ)^2)

/-- The size and Lipschitz bounds hold uniformly on the same closed central
interval as the empirical rank inversion program. The arrays may depend on the
entire level-dependent covariance chart through any continuously varying family. -/
theorem tensor_coefficient_rank {p n:ℕ}[NeZero p][NeZero n](P:RowLaw p){M H η:ℝ}(mp:0≤M)(hp:0≤H)
    (st:standardRows P)(mom:momentBound P 6 M)
    (c:ℝ→ℝ)(k:ℝ→Tensor p 4)(g:ℝ→Slots p 3→Slots p 3→ℝ)
    (b₀:LevelJetBound c η H)(b₄:∀i,LevelJetBound (fun a=>k a i) η H)
    (b₃:∀i j,LevelJetBound (fun a=>g a i j) η H):
    ScaledRankChart (fun a=>(c a+lin (k a) (moment P 4)+bil (g a) (moment P 3) (moment P 3))/(n:ℝ)) η
      (tensorRankConstant p H*sqrt (ratePrice n M)):=by
  obtain ⟨m4,m3⟩:=tensor_root_prices P mp st mom
  let R:=sqrt (1+M)
  have r1:1≤R:=by simpa [R] using sqrt_le_sqrt (show 1≤1+M by linarith)
  have c0:=b₀.chart.enlarge (show H≤H*R by simpa using mul_le_mul_of_nonneg_left r1 hp)
  have k4(i:Slots p 4):ScaledRankChart (fun t=>k t i*moment P 4 i) η (H*(p*R)):=
    ((b₄ i).chart |> (mul_chart · (moment P 4 i))).enlarge (mul_le_mul_of_nonneg_left (m4 i) hp)
  have k3(i j:Slots p 3):ScaledRankChart (fun t=>g t i j*(moment P 3 i*moment P 3 j)) η (H*((p:ℝ)^2*R)):=
    ((b₃ i j).chart |> (mul_chart · (moment P 3 i*moment P 3 j))).enlarge (mul_le_mul_of_nonneg_left (m3 i j) hp)
  have sum:=add_chart (add_chart c0 (sum_chart k4)) (sum_chart (fun i=>sum_chart (k3 i)))
  have scaled:=mul_chart sum ((n:ℝ)⁻¹)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have price:sqrt (ratePrice n M)=R/(n:ℝ):=by
    rw [ratePrice,sqrt_div (by linarith:0≤1+M),sqrt_sq np.le]
  rw [price]
  convert scaled using 1
  · ext t;simp only [CubeTensorMoments.lin,CubeTensorMoments.bil,div_eq_mul_inv,mul_assoc]
  · rw [abs_of_pos (inv_pos.mpr np),tensorRankConstant,div_eq_mul_inv];ring
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.tensor_coefficient_rank
