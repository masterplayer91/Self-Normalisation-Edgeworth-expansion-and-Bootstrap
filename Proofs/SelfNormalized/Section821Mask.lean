import SelfNormalized.Section821Group
import SelfNormalized.Section819MaskGroup
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}
theorem mask_crossing {J:ℝ} (h:Parameters ν B η β M κ U u γ) (zn:0≤z)
    (cp:0<c) (cu:c≤1/8) (jn:0≤J) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s,curve A s∈Icc η (1-η)→
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    (sample P n).real {x|edge P D₀ a₀ s x≤J*(maskBill A s z c x+(rate n p)^2)}≤
      C*(rate n p)^2:=by
  have Kp:=h.lower.trans_le h.ordered
  have Mn:=h.moment
  obtain ⟨C,cp',strip⟩:=group h.freq_pos h.gap_lo h.gap_hi Mn Kp h.eta_pos h.eta_lt gn
  let F:=sumBudget U η z*(25*deletionConstant (expanded M η) c)
  have fn:0≤F:=by unfold F sumBudget deletionConstant expanded;positivity
  let V:=25*J*F+J
  have vn:0≤V:=by unfold V;positivity
  let T:=25*C*(V+1)+10
  have t10:10≤T:=le_add_of_nonneg_left (by positivity)
  have tp:0<T:=by linarith
  refine ⟨T,tp,?_⟩
  intro n p _ _ P A given fac s cent D₀ a₀ size₀
  have data:=Move.design given
  have gap:SelfNormalized.Specification.projectedGap P 1 u γ := by
    intro H ne small
    refine given.gap H ne (small.trans ?_)
    have hl:1≤1*(1+log n):=by
      rw [one_mul]
      exact le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos n))
    exact_mod_cast hl.trans (Nat.le_ceil _)
  by_cases large:1≤T*(rate n p)^2
  · exact measureReal_le_one.trans large
  have small:=not_le.mp large
  have ru:rate n p≤1:=by
    by_contra! h
    have u₁:=one_le_pow₀ (n:=2) h.le
    exact large (one_le_mul_of_one_le_of_one_le (by linarith) u₁)
  have hn:10<n:=by
    rw [rate_squared,←mul_div_assoc] at small
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have le:=le_mul_of_one_le_right tp.le (one_le_pow₀ (n:=3) (logSize_ge_one n p))
    have a:10<(n:ℝ):=by linarith only [le,t10,(div_lt_iff₀ np).mp small]
    exact_mod_cast a
  suffices aux:∀(k l:ℕ) [NeZero k] [NeZero l] [NeZero (k+l)],
      k+l≤3*k → k+l≤3*l → 2*((k+l+4)/5)≤k → rate (k+l) p≤1→
      (sample P (k+l)).real {x|edge P D₀ a₀ s x≤J*(maskBill A s z c x+(rate (k+l) p)^2)}≤
        T*(rate (k+l) p)^2 by
    let k:=2*((n+4)/5)
    let l:=n-k
    have e:k+l=n:=by unfold l k;omega
    haveI:NeZero k:=⟨by unfold k;omega⟩
    haveI:NeZero l:=⟨by unfold l k;omega⟩
    haveI:NeZero (k+l):=⟨by omega⟩
    have reduced:=aux k l (by unfold k l;dsimp [k];omega) (by unfold k l;dsimp [k];omega)
      (by rw [e]) (by rwa [e])
    let claim (m:ℕ) [NeZero m]:Prop:=(sample P m).real {x|edge P D₀ a₀ s x≤J*(maskBill A s z c x+(rate m p)^2)}≤T*(rate m p)^2
    change claim n
    change claim (k+l) at reduced
    simpa only [e] using reduced
  intro k l _ _ _ bk bl big rk
  let r:=(rate (k+l) p)^2
  have rn:0≤r:=sq_nonneg _
  let f:=fun y:Rows k p=>(25*J)*unionBill A s z (groupOmit (k+l) p c) y+J*r
  have hf(Q:ProbabilityMeasure (Vec p))(q:fourthClass Q (expanded M η)):Charge (sample Q k) f (V*r):=by
    have a:=union_charge data fac Kp h.eta_pos zn cent (sample Q k) (groupOmit (k+l) p c) (group_meas c)
      (by unfold deletionConstant expanded; positivity : 0≤25*deletionConstant (expanded M η) c*r)
      (fun j=>group_price Q j cp cu (Nat.le_add_right k l) bk rk (q j).1 (q j).2)
    have y:=(a.mul (show 0≤25*J by positivity)).shift (mul_nonneg jn rn)
    rw [show V*r=25*J*(F*r)+J*r by dsimp only [V];ring]
    rw [show F*r=sumBudget U η z*(25*deletionConstant (expanded M η) c*r) by dsimp [F];ring]
    exact y
  have inv(x):f (rows (negs p) x)=f x:=by dsimp only [f];rw [mask_group_inv]
  have cost:=strip bk bl P A data gap fac cent (mul_nonneg vn rn) D₀ a₀ size₀ f hf inv
  obtain ⟨e,cov⟩:=permutations k l big
  let E:Set (Rows (k+l) p):={x|edge P D₀ a₀ s x≤f (halves k l x).1}
  let N:=fun a:Blocks=>shuffle (e a) ⁻¹' E
  have sub:{x:Rows (k+l) p|edge P D₀ a₀ s x≤J*(maskBill A s z c x+r)} ⊆⋃a,N a:=by
    intro x hx
    obtain ⟨a,hi⟩:=mask_find_group A s zn e cov x c
    apply Set.mem_iUnion.mpr;refine ⟨a,?_⟩
    change edge P D₀ a₀ s (shuffle (e a) x)≤f (batch e a x)
    rw [edge_perm];dsimp only [f]
    exact hx.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hi r) jn).trans_eq (by ring))
  have each(a): (sample P (k+l)).real (N a)≤C*(V*r+r):=by
    have u:(sample P (k+l)).real (N a)≤(sample P (k+l)).real E:=
      ENNReal.toReal_mono (measure_ne_top _ _) ((perm_law P (e a)).measure_preimage_le _)
    exact u.trans cost
  have all:=((measureReal_mono (μ:=sample P (k+l)) sub).trans (measureReal_iUnion_fintype_le N)).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _=>each i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at all
  apply all.trans;norm_num
  change _≤T*r;dsimp only [T];linarith only [rn]


end OrdinaryWildThreeHalves.EvenFit.Moving
