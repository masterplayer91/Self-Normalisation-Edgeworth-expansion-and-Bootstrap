import SelfNormalized.Section821Side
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

def edge [NeZero p] (P:ProbabilityMeasure (Vec p)) (H:Table p) (a s:ℝ) (x:Rows n p):=
  rootDim p* |maximum .absolute x+a*contraction H (gramDiff P x)-s|

theorem edge_perm [NeZero p] (e:Equiv.Perm (Fin n)) (x:Rows n p):
    edge P H a s (shuffle e x)=edge P H a s x:=by
  have r:gramDiff P (shuffle e x)=gramDiff P x:=by
    funext i j
    simp only [gramDiff,raw,Pi.sub_apply,id_eq,shuffle]
    rw [Equiv.sum_comp e (fun l=>x l i*x l j)]
  rw [edge,edge,perm_max,r]

theorem neg_diff (P:ProbabilityMeasure (Vec p)) (x:Rows n p):
    gramDiff (law (negs p) P) (rows (negs p) x) = gramDiff P x := by
  have eq : pop id (law (negs p) P)=pop id P :=funext fun i=>funext fun j=>neg_corr P i j
  funext i j
  simp only [gramDiff,eq,Pi.sub_apply,raw,rows,reflect,negs,pm,Bool.false_eq_true,
    if_false,neg_one_mul,neg_mul_neg]

def Pair (n:ℕ) (P:ProbabilityMeasure (Vec p)) (s:ℝ)
    (v:Rows k p→ℝ) (d:ℝ) : Prop:=
  Costs n P s v d ∧ Costs n (law (negs p) P) s (fun x=>v (rows (negs p) x)) d

theorem pair (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d a:ℝ},curve F s∈Icc η (1-η) → 0≤d →
    ∀H:Table p, a^2*gramMass H^2≤G*logSize 1 p →
    ∀(v:Rows k p→ℝ) (w:Rows l p→ℝ), Pair (k+l) P s v d → Pair (k+l) P s w d →
    (sample P (k+l)).real {x|edge P H a s x≤v (halves k l x).1+w (halves k l x).2} ≤
      C*(d+rate (k+l) p^2):=by
  obtain ⟨C,cp,bnd⟩:=side up r0 r1 mn kp ep eu gn
  refine ⟨2*C,by positivity,?_⟩
  intro k l p _ _ _ _ bk bl P κ F data gap fac s d a tc dn H mass v w cv cw
  let b:=negs p
  let Q:=law b P
  let E: Set (Rows (k+l) p):={x |rootDim p* |OrdinaryWildThreeHalves.score x+
      a*contraction H (gramDiff P x)-s|≤v (halves k l x).1+w (halves k l x).2}
  let Z: Set (Rows (k+l) p):={x |rootDim p* |OrdinaryWildThreeHalves.score x+
      a*contraction H (gramDiff Q x)-s|≤v (rows b (halves k l x).1)+w (rows b (halves k l x).2)}
  have inv {m:ℕ} (x:Rows m p):rows b (rows b x)=x:=by
    funext i j;simp [rows,reflect,b,negs,pm]
  have sub:{x |edge P H a s x≤v (halves k l x).1+w (halves k l x).2}⊆E∪rows b ⁻¹' Z:=by
    intro x hx
    change rootDim p* |maximum .absolute x+_-s|≤_ at hx
    rcases either_max x with ll|rr
    · rw [ll] at hx;exact Or.inl hx
    · right;rw [rr] at hx
      change rootDim p* |OrdinaryWildThreeHalves.score (rows b x)+a*contraction H (gramDiff Q (rows b x))-s|≤
        v (rows b (rows b (halves k l x).1))+w (rows b (rows b (halves k l x).2))
      rw [inv,inv,show gramDiff Q (rows b x)=gramDiff P x from neg_diff P x]
      exact hx
  have hP:=bnd bk bl P F data gap fac tc dn H mass v w cv.1 cw.1
  have hQ:=bnd bk bl Q F (rotated b P data) (rotate_gap b gap)
    (fun i j=>(fac i j).trans (neg_corr P i j).symm) tc dn H mass _ _ cv.2 cw.2
  have pull:(sample P (k+l)).real (rows b ⁻¹' Z)≤(sample Q (k+l)).real Z:=
    ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law b P (k+l)).measure_preimage_le _)
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
    ((add_le_add hP (pull.trans hQ)).trans_eq (by ring))

end OrdinaryWildThreeHalves.EvenFit.Moving
