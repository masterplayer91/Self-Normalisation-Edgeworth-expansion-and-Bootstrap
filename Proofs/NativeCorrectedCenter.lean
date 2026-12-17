import CenterUniformity
import BinomialRankCorrection
open Real Set Filter MeasureTheory Finset Matrix
open scoped Topology BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 750000
set_option maxRecDepth 1500

/-- Actual finite-n binomial weights and the genuine unknown joint moments.
No auxiliary error, Taylor regularity or integrability hypothesis is supplied
by the user of the theorem. -/
theorem native_corrected_center {p:ℕ}{κ Λ η:ℝ}(kp:0<κ)(Lp:0<Λ)(ep:0<η)(C:ℝ)
    (q c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hk:IsCompact K)(diag:∀e∈K,∀i,e.1 i i=1)
    (data:∀e∈K,∃A:Mat (p+1),A*A.transpose=Matrix.of e.1 ∧ (Matrix.of e.2.1)*(A*A.transpose)=1 ∧ spectrum (A*A.transpose) κ Λ)
    (lvl:∀e∈K,η<e.2.2 ∧ e.2.2<1-η)(qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (ge:∀e∈K,q=ᶠ[𝓝 (e.1,e.2.2)] scatterRadius (p+1))
    (qr:ContDiff ℝ 7 q)(cr:ContDiff ℝ 7 c)(kr:∀i,ContDiff ℝ 7 (fun s=>k s i))(gr:∀i j,ContDiff ℝ 7 (fun s=>g s i j)):
    ∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,∀e∈K,∀(P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      ∀A:Mat (p+1),A*A.transpose=correl P→(A*A.transpose:Entries (p+1))=e.1→
      let h:=(sqrt (n:ℝ))⁻¹
      let entry:=fun D=>finiteRankCenter D (rankCoupling P) Prod.fst (fun w=>A.mulVec w.2) e.1 (h^2) ((n.choose 2:ℝ)*h^6)
      let S:=(e.1,e.2.2)
      |entry (fun j:ℕ=>leadingReference j C q c k g e)-entry (fun j:ℕ=>leadingReference j C q 0 0 0 e)-
        (c S+lin (k S) (moment P 4)+bil (g S) (moment P 3) (moment P 3))/(n:ℝ)|≤B*(1+M)/(n:ℝ)^2:=by
  obtain ⟨B,bp,finite⟩:=uniform_finite_center_contrast kp Lp ep C q c k g K hk diag data lvl qp cap ge qr cr kr gr
  have sg(i j:Slots (p+1) 3):ContinuousOn (fun e:Nuisance (p+1)=>g (e.1,e.2.2) i j) K:=
    ((gr i j).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn
  obtain ⟨D,dp,bin⟩:=uniform_finite_correction K hk (fun e:Nuisance (p+1)=>g (e.1,e.2.2)) sg
  refine ⟨B+D,add_pos bp dp,?_⟩
  have zn:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [zn.eventually finite,eventually_ge_atTop (1:ℕ)] with n use n1
  intro e he P M mp std mom A fac ae h entry S
  letI:NeZero n:=⟨by omega⟩
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have sc:(n:ℝ)*h^2=1:=by dsimp [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have ec:h^2=(n:ℝ)⁻¹:=by dsimp [h];rw [inv_pow,sq_sqrt np.le]
  let t:ℝ:=(n.choose 2:ℝ)*h^6
  obtain ⟨cover,eq⟩:=binomial_two_rank sc
  rw [←ec] at use
  let F:=fun j:ℕ=>leadingReference j C q c k g e
  let G:=fun j:ℕ=>leadingReference j C q 0 0 0 e
  let J:=c S+lin (k S) (moment P 4)+bil (g S) (moment P 3) (moment P 3)
  let d:=finiteCorrection P (c S) (k S) (g S) (h^2) t
  have f:|entry F-entry G-d|≤B*(1+M)*(h^2)^2:=use t cover e he P mp std mom A fac ae
  have b:|d-h^2*J|≤D*(1+M)*(h^2)^2:=bin e he P mp mom _ _ _ _ eq
  have tr:=abs_sub_le (entry F-entry G) d (h^2*J)
  change |entry F-entry G-J/(n:ℝ)|≤_
  rw [div_eq_inv_mul,←ec]
  apply tr.trans ((add_le_add f b).trans_eq ?_)
  rw [ec,inv_pow,div_eq_mul_inv];ring

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_corrected_center
