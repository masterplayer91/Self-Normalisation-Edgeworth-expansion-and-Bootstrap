import SelfNormalized.Section821LipGate
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

open SelfNormalized.WildCube (Parameters Data fitted wildCDF signedError)
open SelfNormalized.Experiments (maximum uniformError wildSingle)
open SelfNormalized.Specification (projectedGap)
open Moving (edge dim_eq)
variable {ν:ProbabilityMeasure ℝ} {β u γ a c Q G C K W N d:ℝ}
  {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ} {H T:Table p}
set_option maxHeartbeats 4400000

/-- Under the fourth-moment and gap assumptions, replacing the fitted
cutoff by a fixed Gaussian radius plus the additive row correction
changes the decision with probability at most a cubic rate. -/
theorem shift_transfer (h:Parameters ν B η β M κ U u γ):
    ∃L c:ℝ,0<L ∧ 0<c ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    c*√(logSize 1 p) ≤ cubeDerivative P A s ∧
    (sample P n).real (shiftsDecision ν P (priceTable n P A univ s)
      (1/cubeDerivative P A s) (curve A s) s) ≤ L*(logSize n p^3/n):=by
  have ep:=h.eta_pos
  have eu:=h.eta_lt
  have up:=h.lower.trans_le h.ordered
  have el:η/2<1/2:=by linarith
  obtain ⟨K,kp,tay⟩:=central_cube_taylor (M:=M) h.lower up (half_pos ep) el
  obtain ⟨I,i1,inv⟩:=radius_comparison up ep eu
  obtain ⟨J,jp,low⟩:=TwoSided.inverse up (half_pos ep) el
  have ip:=zero_lt_one.trans_le i1
  let c:=1/(2*J)
  have cp:0<c:=by unfold c;positivity
  let N:=4/c+1
  have n1:1≤N:=le_add_of_nonneg_left (by positivity)
  have nn:4≤c*N:=by
    unfold N;rw [mul_add,mul_div_cancel₀ _ cp.ne'];linarith
  let W:=priceConst κ U η
  let G:=(W/c)^2
  have gn:0≤G:=sq_nonneg _
  obtain ⟨V,d₁,vp,p₁,u₁,cross⟩:=Moving.fixed_rank_crossing h n1 gn
  obtain ⟨Z,d₂,zp,p₂,mse⟩:=square_local h
  let d:=shiftWindow d₁ d₂ c K I
  obtain ⟨dp,da,db,dk,di⟩:=window_props p₁ p₂ cp kp ip
  have du:d≤η/2:=da.trans u₁
  obtain ⟨C,_,common⟩:=common_price_lipschitz (M:=M) h.lower up (half_pos ep) el
  obtain ⟨F,fp,strip⟩:=edge_charge h.freq_pos h.gap_lo h.gap_hi h.moment
    up ep eu gn (shrink_pos kp cp).le (C+W)
  let Y:=M*W^2/(d/2)^2
  have yn:0≤Y:=by have :=h.moment;unfold Y;positivity
  refine ⟨V+Z/d^2+Y+F,c,by change 0<d at dp;positivity,cp,?_⟩
  intro n p _ _ P A data fac s sc
  let H:=priceTable n P A univ s
  let Q:=cubeDerivative P A s
  have data':=Move.design data
  have sc':curve A s∈Icc (η/2) (1-η/2):=⟨by linarith only [ep,sc.1],by linarith only [ep,sc.2]⟩
  have q(t:ℝ):=tay p P A data' fac s t sc'
  have ql:c*√(logSize 1 p)≤Q:=secant_lower data' A fac jp kp ep sc
    (fun _ st tc=>low p P A data' fac st sc' tc) q
  refine ⟨ql,?_⟩
  have pm:gramMass H≤W*logSize 1 p:=price_norm data' h.lower up A fac ep eu sc' n
  have size:=shifted_mass pm cp ql
  obtain ⟨E,ee,out⟩:=cross n p P A data fac s sc H (1/Q) size
  obtain ⟨v,cost,est⟩:=mse n p P A data fac s sc
  obtain ⟨T,tm,ctl⟩:=common p P A data' fac
  let E₁:Set (Rows n p):={x|d^2≤v x}
  let E₂:Set (Rows n p):={x|(d/2)^2≤contraction H (gramDiff P x)^2}
  let E₃:Set (Rows n p):={x|edge P H (1/Q) s x≤shrinkCost K c*freezeBill P (merged T H) x}
  let R:=logSize n p^3/n
  have e₁:(sample P n).real E₁≤Z/d^2*R:=
    (cost.large (by positivity:0<d^2)).trans_eq (by unfold R;ring)
  have e₂:(sample P n).real E₂≤Y*R:=fixed_outlier h data' fac sc dp
  have e₃:(sample P n).real E₃≤F*R:=strip n p P A data' (single_gap zero_lt_one data)
    fac sc H _ size (merged_mass tm pm)
  have sub:shiftsDecision ν P H (1/Q) (curve A s) s⊆((E∪E₁)∪E₂)∪E₃:=by
    intro x bad
    by_cases hx:x∈(E∪E₁)∪E₂
    · exact Or.inl hx
    have ex:x∉E:=fun a=>hx (Or.inl (Or.inl a))
    have vx:v x<d^2:=lt_of_not_ge fun a=>hx (Or.inl (Or.inr a))
    have ux:contraction H (gramDiff P x)^2<(d/2)^2:=lt_of_not_ge fun a=>hx (Or.inr a)
    exact Or.inr (shift_gate h data fac sc ip kp cp dp du dk di nn
      (inv p P A data' fac s sc) rfl ql q
      (fun t tc=>ctl n s t sc' tc) x bad
      (fun t ht=>out x ex t (ht.trans da))
      (fun t ht=>(est x t (ht.trans db)).trans_lt vx) ux)
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans
    ((add_le_add ((measureReal_union_le ..).trans
      (add_le_add ((measureReal_union_le ..).trans (add_le_add ee e₁)) e₂)) e₃).trans_eq ?_))
  unfold R;ring

end OrdinaryWildThreeHalves.EvenFit
