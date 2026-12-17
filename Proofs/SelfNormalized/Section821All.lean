import SelfNormalized.Section821Pair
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
theorem width_strip {M U η u γ z:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (zn:0≤z) (V:ℝ) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀{h l p:ℕ} [NeZero h] [NeZero l] [NeZero (h+l)] [NeZero p],
    h+l≤3*h → h+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    (sample P (h+l)).real {x|edge P D₀ a₀ s x≤
        allWidth (h+l) P A s z V x} ≤ C * rate (h+l) p^2 := by

  obtain ⟨C,cp,q⟩:=pair up r0 r1 mn kp ep eu gn
  let b:=totalCost M U η z V
  have bp:0≤b:=total_nn_cost mn _ _ _ _
  refine ⟨C*(b+1),by positivity,?_⟩
  intro h l p _ _ _ _ h1 h2 P κ A data gap fac s cent D₀ a₀ size₀
  let r:=rate (h+l) p
  have f {i:ℕ} [NeZero i] (bal:h+l≤3*i):
      Pair (h+l) P s (allWidth (h+l) P A s z V (h:=i)) (b*r^2):=by
    refine ⟨total_estimate bal data fac kp ep eu zn cent mn V,?_⟩
    have alt:=total_estimate bal (rotated (negs p) P data) (A:=A)
      (fun i j=>(fac i j).trans (neg_corr P i j).symm) kp ep eu zn cent mn V
    have e:(fun x:Rows i p=>allWidth (h+l) P A s z V (rows (negs p) x))=
        allWidth (h+l) (law (negs p) P) A s z V:=by
      funext x
      have eq {k:ℕ}(J:Fin k→Fin p):pop J (law (negs p) P)=pop J P:=
        funext fun i=>funext fun j=>neg_corr P _ _
      simp only [allWidth,EvenFit.width,eq,blockFourth,total,Pi.sub_apply,raw,rows,reflect,negs,pm,Bool.false_eq_true,
        if_false,neg_one_mul,neg_mul_neg,show ∀a:ℝ,(-a)^4=a^4 by intro a;ring,
        av,energy,sum_neg_distrib,neg_div,neg_sq]
    rw [e]
    exact alt
  have bd:=q h1 h2 P A data gap fac cent (mul_nonneg bp (sq_nonneg r))
    D₀ size₀ _ _ (f h1) (f h2)
  refine (measureReal_mono ?_).trans (bd.trans_eq ?_)
  · intro x hx
    exact le_trans hx (split_total zn P A s V x)
  · unfold r;ring

theorem cost_all (h:Parameters ν B η β M κ U u γ) (zn:0≤z) (V:ℝ) (gn:0≤G):
    ∃L:ℝ,0<L ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    (sample P n).real {x|edge P D₀ a₀ s x≤allWidth n P A s z V x} ≤ L * rate n p^2 := by
  obtain ⟨L,lp,b⟩:=width_strip h.freq_pos h.gap_lo h.gap_hi h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt zn V gn
  refine ⟨L+1,by positivity,?_⟩
  intro n p _ _ P A data fac s central D₀ a₀ size₀
  by_cases nn:2≤n
  · let a:=n/2
    let l:=n-a
    have al:a+l=n:=by unfold l a;omega
    haveI:NeZero a:=⟨by unfold a;omega⟩
    haveI:NeZero l:=⟨by unfold l a;omega⟩
    haveI:NeZero (a+l):=⟨by omega⟩
    have e:=b (h:=a) (l:=l) (by unfold l a;omega) (by unfold l a;omega) P A
      (Move.design data) (single_gap zero_lt_one data) fac s central D₀ a₀ size₀
    rw [al] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  · have z0:(1:ℝ)≤rate n p^2:=by
      rw [rate_sq]
      have eq:(n:ℝ)=1:=by exact_mod_cast (show n=1 by have := NeZero.pos n;omega)
      rw [eq,div_one];exact one_le_pow₀ (logSize_ge_one ..)
    exact (measureReal_le_one).trans (z0.trans (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_left lp.le)))


end OrdinaryWildThreeHalves.EvenFit.Moving
