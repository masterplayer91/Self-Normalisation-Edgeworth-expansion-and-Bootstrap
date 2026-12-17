import SelfNormalized.Section827TubeMean
import SelfNormalized.Section827TubeFaces
import SelfNormalized.Section827TubeWeight
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 600000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


open SelfNormalized.Specification (correl spectralBounds)
variable [NeZero p] [NeZero n] {T D C H B η V κ:ℝ} {k:ℕ}
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {g f:RankPlane p→ℂ}


def stableScatter (P:RowLaw p) (n:ℕ) (D:ℝ):Set (Rows n p):=(badScatter P n D)ᶜ

theorem protected_meas (P:RowLaw p) (n:ℕ) (D:ℝ):MeasurableSet (stableScatter P n D):=by
  have hl:Measurable (fun x:Rows n p=>‖scatterEntry (normalizedRows x)-correl P‖):=by
    unfold scatterEntry normalizedRows;fun_prop
  exact (measurableSet_le hl measurable_const).compl.compl

def tubeCost (p:ℕ) (c B V T M:ℝ):=3*jetBudget p c B V+2*T*|1+p*M|

theorem tube_set (hm:momentBound P 6 M)
    (cor:Correlation (correl P) κ U) (kp:0<κ) (up:0<U) (dp:0<D)
    (ds:4*D≤1/2) (small:36*(p:ℝ)*(4*D)≤κ/2) (ep:0<η) (hn:0≤H)
    (ready:ChartReady (η/2) D H (correl P) χ) (q:KernelLaw n T w K) (tn:0≤T)
    (le:1/(n:ℝ)^2≤(η/2)/(16*(p:ℝ))) (cut:∀v,2*D<‖v‖ → χ v=0)
    (hd:d₀∉badScatter P n D) (price:MarkPrice P n c B) (ap:0<c) (bn:0≤B) (vp:0<V)
    (lip:JetLip w χ (η/2) c V d₀) (ha:a∈Icc η (1-η))
    {r:ℝ} (rp:0<r) (rs:1/(n:ℝ)^2≤r) (re:r≤η/4):
    (∫x in {x|x∈stableScatter P n D ∧ |rawRank x-a|≤r},sixthWidth x ∂sample P n) ≤
      tubeCost p c B V T M*(1/(n:ℝ))^2*r:=by
  let s:=a-2*r
  let t:=a+r
  have hs:s∈Icc (η/2) (1-η/2):=by unfold s;constructor <;> linarith [ha.1,ha.2]
  have ht:t∈Icc (η/2) (1-η/2):=by unfold t;constructor <;> linarith [ha.1,ha.2]
  let δ:=1/(n:ℝ)^2
  have dn:0≤δ:=by unfold δ;positivity
  have hv:(s,-δ)∈jetArea p (η/2):=⟨hs,abs_le.mp (by rw [abs_neg,abs_of_nonneg dn];exact le)⟩
  have hu:(t,δ)∈jetArea p (η/2):=⟨ht,abs_le.mp (by rw [abs_of_nonneg dn];exact le)⟩
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  have hi:SmoothBand 4 (scatterOrder p) n H (upper w χ d₀ t):=
    (ready le d₀ near t ht w q.wc q.bd).2.2.2
  have lo:SmoothBand 4 (scatterOrder p) n H (lower w χ d₀ s):=
    (ready le d₀ near s hs w q.wc q.bd).2.2.1
  have eq:jetBand w χ d₀ (s,-δ)=scatterWeight 4 n (lower w χ d₀ s):=by
    unfold jetBand lower inset
    simp only [sub_eq_add_neg,δ]
  have v:=lip.1 _ hv
  rw [eq] at v
  obtain ⟨li,lv⟩:=weighted_profile hm hn lo v (center d₀)
  have eq':jetBand w χ d₀ (t,δ)=scatterWeight 4 n (upper w χ d₀ t):=rfl
  have v':=lip.1 _ hu
  rw [eq'] at v'
  obtain ⟨ui,uv⟩:=weighted_profile hm hn hi v' (center d₀)
  let S:={x:Rows n p|x∉badScatter P n D ∧ s<rawRank x ∧ rawRank x≤t}
  have sm:MeasurableSet S:=(protected_meas P n D).inter
    ((measurableSet_lt measurable_const raw_rank_measurable).inter
      (measurableSet_le raw_rank_measurable measurable_const))
  obtain ⟨wi,we⟩:=sixthWidth_mean (n:=n) P M hm
  have h:=(tube_faces cor kp up dp ds small (half_pos ep) ready q tn le cut hd hs ht
    (by unfold s t;linarith))
  have e:=jet_mean_move price ap bn vp lip hu hv
  have diff:=(show |(∫x,sixthWidth x*trial (center d₀) (upper w χ d₀ t) x ∂sample P n)-
      (∫x,sixthWidth x*trial (center d₀) (lower w χ d₀ s) x ∂sample P n)|≤
      jetBudget p c B V/(n:ℝ)^2*‖(t,δ)-(s,-δ)‖ from by
    rw [uv,lv,←eq,←eq'];exact e)
  have wn:=fun x:Rows n p=>(sixthWidth_pos x).le
  have e0:=we.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have v0:=tube_int (lo:=trial (center d₀) (lower w χ d₀ s)) (hi:=trial (center d₀) (upper w χ d₀ t))
    wi wn e0 sm li ui (show 0≤2*T/(n:ℝ)^2 by positivity) diff h
  have sub:{x|x∈stableScatter P n D ∧ |rawRank x-a|≤r} ⊆ S:=by
    intro x hx
    change x∈stableScatter P n D ∧ |rawRank x-a|≤r at hx
    obtain ⟨l,u⟩:=abs_le.mp hx.2
    exact ⟨hx.1,by unfold s;linarith,by unfold t;linarith⟩
  have norm:‖(t,δ)-(s,-δ)‖≤3*r:=by
    rw [Prod.norm_def]
    change max ‖t-s‖ ‖δ- -δ‖≤_
    simp only [Real.norm_eq_abs, max_le_iff, abs_le,s,t]
    change δ≤r at rs
    constructor <;> constructor <;> linarith
  have jn:0≤jetBudget p c B V:=by
    have g:=expCost_pos ap (4*firstOrder p (scatterOrder p+1))
    unfold jetBudget;positivity
  refine (setIntegral_mono_set (s:={x|x∈stableScatter P n D ∧ |rawRank x-a|≤r}) (t:=S) wi.integrableOn (ae_of_all _ wn) (Filter.Eventually.of_forall (fun x hx=>sub hx))).trans
    (v0.trans ?_)
  have step:2*T/(n:ℝ)^2≤2*T*r:=by
    simpa only [←mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left rs (by positivity:0≤2*T)
  refine (add_le_add (mul_le_mul_of_nonneg_left norm (by positivity))
    (mul_le_mul_of_nonneg_right step (by positivity))).trans_eq ?_
  unfold tubeCost;ring

#print axioms tube_set

end SelfNormalized.TwoRunBounds.Pop
end
