import SelfNormalized.Section821Group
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
theorem lost_strip {M K η u γ c J:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K)
    (ep:0<η) (eu:η<1/2) (cp:0<c) (cu:c≤1/8) (jn:0≤J) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p],∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s,curve A s∈Icc η (1-η)→
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    (sample P n).real {x|edge P D₀ a₀ s x≤J*(fraction c x+(rate n p)^2)}≤
      C*(rate n p)^2:=by
  obtain ⟨C,cp',strip⟩:=group up r0 r1 Mn Kp ep eu gn
  let U:=25*deletionConstant (expanded M η) c
  have un:0≤U:=by unfold U deletionConstant expanded;positivity
  let V:=25*J*U+J
  have vn:0≤V:=by unfold V;positivity
  let T:=25*C*(V+1)+10
  have t10:10≤T:=le_add_of_nonneg_left (by positivity)
  have tp:0<T:=by linarith
  refine ⟨T,tp,?_⟩
  intro n p _ _ P κ A data gap fac s cent D₀ a₀ size₀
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
      (sample P (k+l)).real {x|edge P D₀ a₀ s x≤J*(fraction c x+(rate (k+l) p)^2)}≤
        T*(rate (k+l) p)^2 by
    let k:=2*((n+4)/5)
    let l:=n-k
    have e:k+l=n:=by unfold l k;omega
    haveI:NeZero k:=⟨by unfold k;omega⟩
    haveI:NeZero l:=⟨by unfold l k;omega⟩
    haveI:NeZero (k+l):=⟨by omega⟩
    have z:=aux k l (by unfold k l;dsimp [k];omega) (by unfold k l;dsimp [k];omega)
      (by rw [e]) (by rwa [e])
    let claim (m:ℕ) [NeZero m]:Prop:=(sample P m).real {x|edge P D₀ a₀ s x≤J*(fraction c x+(rate m p)^2)}≤T*(rate m p)^2
    change claim n
    change claim (k+l) at z
    simpa only [e] using z
  intro k l _ _ _ bk bl big rk
  let r:=(rate (k+l) p)^2
  have rn:0≤r:=sq_nonneg _
  let f:=fun y:Rows k p=>(25*J)*groupMass (k+l) c y+J*r
  have hf(Q:ProbabilityMeasure (Vec p))(q:fourthClass Q (expanded M η)):Charge (sample Q k) f (V*r):=by
    have z:=group_charge cp cu (Nat.le_add_right k l) bk rk Q q
    have y:=(z.mul (show 0≤25*J by positivity)).shift (mul_nonneg jn rn)
    rw [show V*r=25*J*(U*r)+J*r by dsimp only [V];ring]
    exact y
  have inv(x):f (rows (negs p) x)=f x:=by dsimp only [f];rw [group_inv]
  have cost:=strip bk bl P A data gap fac cent (mul_nonneg vn rn) D₀ a₀ size₀ f hf inv
  obtain ⟨e,cov⟩:=permutations k l big
  let E:Set (Rows (k+l) p):={x|edge P D₀ a₀ s x≤f (halves k l x).1}
  let N:=fun a:Blocks=>shuffle (e a) ⁻¹' E
  have sub:{x:Rows (k+l) p|edge P D₀ a₀ s x≤J*(fraction c x+r)} ⊆⋃a,N a:=by
    intro x hx
    obtain ⟨a,hi⟩:=find_group e cov x c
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
open SelfNormalized.WildCube.Leverage (uniform_adaptive cubic_eq)
open SelfNormalized.Specification (matching)
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)
variable {J K:ℝ}
theorem uniform_restoration {κ:ℝ} (wt:matching ν B) (mn:0≤M) (kp:0<K) (ep:0<η)
    (eu:η<1/2) (bp:0<b) (r0:0≤ρ) (r1:ρ<1) (cp:0<c) (cu:c≤1/8) (jp:0<J) (gn:0≤G):
    ∃C D:ℝ,0<C ∧ 0<D ∧ ∀(n p:ℕ)[NeZero n][NeZero p]
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K→projectedGap P 1 b ρ→
    (∀i j,(∑z,A i z*A j z)=WildCountSupport.Specification.correl P i j)→
    ∀s,curve A s∈Icc η (1-η)→
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    ∃E:Set (Rows n p),(sample P n).real E≤C*(rate n p)^2 ∧
    ∀x,x∉E→∀t,curve A t∈Icc (η/2) (1-η/2)→
      let d:= |(actual ν x t-curve A t)-keptGap ν A c x t|
      d≤D*(fraction c x+(rate n p)^2) ∧
      J*d<edge P D₀ a₀ s x:=by
  let e:=η/2/2
  have ph:=half_pos ep
  have pe:0<e:=half_pos ph
  obtain ⟨A₀,C,ap,cp',g⟩:=uniform_adaptive (κ:=κ) wt mn kp ph
  let S:=maskCost K e
  have sp:0<S:=exp_pos _
  let D:=A₀+2*S
  have dp:0<D:=by dsimp only [D];positivity
  obtain ⟨T,tp,h⟩:=lost_strip bp r0 r1 mn kp ep eu cp cu (mul_pos jp dp).le gn
  refine ⟨C+T,D,by positivity,dp,?_⟩
  intro n p _ _ P A data gap fac s sc D₀ a₀ size₀
  obtain ⟨E,_,ce,ok⟩:=g n p P A data fac
  rw [cubic_eq] at ce
  let Z:Set (Rows n p):={x|edge P D₀ a₀ s x≤J*D*(fraction c x+(rate n p)^2)}
  have cz:(sample P n).real Z≤T*(rate n p)^2:=h n p P A data gap fac s sc D₀ a₀ size₀
  refine ⟨E∪Z,((measureReal_union_le ..).trans (add_le_add ce cz)).trans_eq (by ring),?_⟩
  intro x hx t ht d
  have b₁:=restore_all (c:=c) (ok x (fun i=>hx (Or.inl i)) t ht)
  rw [cubic_eq] at b₁
  have b₂:=abs_mask (c:=c) P A data fac kp pe (Move.central_abs A ph ht).1 x
  rw [mask_fraction] at b₂
  have r:d≤D*(fraction c x+(rate n p)^2):=by
    let Y:=maskCDF (standardArray p) (keepColumns c x) (modulus (correlatedObservation A)) t
    have id:d=|(actual ν x t-retained ν c x t)+(Y-curve A t)|:=by
      unfold d keptGap;congr 1;dsimp only [Y];ring
    rw [id]
    apply (abs_add_le ..).trans
    apply (add_le_add b₁ b₂).trans
    change A₀*(fraction c x+(rate n p)^2)+2*(S*fraction c x)≤(A₀+2*S)*(fraction c x+(rate n p)^2)
    nlinarith only [mul_nonneg sp.le (sq_nonneg (rate n p))]
  refine ⟨r,?_⟩
  have z:J*D*(fraction c x+(rate n p)^2)<edge P D₀ a₀ s x:=
    lt_of_not_ge fun a=>hx (Or.inr a)
  rw [mul_assoc] at z
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left r jp.le) z
end OrdinaryWildThreeHalves.EvenFit.Moving
