import SelfNormalized.Section821Screen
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

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

open SelfNormalized.WildCube (signedError)

/-- A CDF of the original rows with deterministic coefficients. The statistic
is evaluated without any bootstrap draw. Censoring only affects the proof. -/
def proxy (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (r c s:ℝ):=
  censored P (priceTable n P F univ s) n (1/cubeDerivative P F s) r c s

theorem proxy_error (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/2):
    ∃L r:ℝ,0<L ∧ 0<r ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) →
    |signedError ν n P (curve F s) - (proxy n P F r c s-curve F s)|≤
      L*rate n p^2:=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  have eu:=h.eta_lt
  obtain ⟨r,rp,lc⟩:=lower_center (κ:=κ) (M:=M) up ep eu
  obtain ⟨D,dn,drop⟩:=observed_central_deletion_full (κ:=κ) h.moment cp cu up (by positivity:0<η/4)
  obtain ⟨L,lp,err⟩:=shifted_error h
  obtain ⟨_,b,_,bp,ctrl⟩:=shift_transfer h
  let W:=priceConst κ U η
  let G:=(W/b)^2
  have mn:=h.moment
  have gn:0≤G:=sq_nonneg _
  refine ⟨L+(M*G/r^2+D+D),r,by positivity,rp,?_⟩
  intro n p _ _ P F data fac s tc
  have orig:=Move.design data
  have t₀:=lc p P F orig fac s tc
  let v:=fun _:Rows n p=>s-r/rootDim p
  have e₁:=drop n p P F orig fac v v (fun _=>⟨t₀,t₀⟩)
  have e₂:=drop n p (law (negs p) P) F (rotated _ P orig)
    (fun i j=>(fac i j).trans (neg_corr P i j).symm) v v (fun _=>⟨t₀,t₀⟩)
  let H:=priceTable n P F univ s
  let Q:=cubeDerivative P F s
  have q:= (ctrl n p P F data fac s tc).1
  have t':curve F s∈Icc (η/2) (1-η/2):=
    ⟨by linarith only [ep,tc.1],by linarith only [ep,tc.2]⟩
  have pm:gramMass H≤W*logSize 1 p:=price_norm orig h.lower up F fac ep eu t' n
  have pr:=hit_price (n:=n) orig mn gn (shifted_mass pm bp q) rp
  have ds:=mul_le_mul_of_nonneg_left (min_le_right 1 (rate n p^2)) dn
  have d: |proxy n P F r c s-shiftedCDF n P H (1/Q) s|≤(M*G/r^2+D+D)*rate n p^2:=
    (screen_cost P n H (1/Q) r c s).trans ((add_le_add (add_le_add pr (e₁.trans ds))
      (e₂.trans ds)).trans_eq (by ring))
  have e:=err n p P F data fac s tc
  rw [←rate_squared] at e
  rw [add_mul]
  refine (abs_sub_le _ (shiftedCDF n P H (1/Q) s-curve F s) _).trans (add_le_add e ?_)
  rwa [sub_sub_sub_cancel_right,abs_sub_comm]

end OrdinaryWildThreeHalves.EvenFit.Moving
