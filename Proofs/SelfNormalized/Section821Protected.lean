import SelfNormalized.Section821Local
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

def protectedTest (P:ProbabilityMeasure (Vec p)) (H:Table p) (a r s:ℝ)
    (x:Rows n p) (j:Fin p) :=
  if r < rootDim p*|swing P H a x| then s else linearTest P H a s x j

theorem protected_meas (P:ProbabilityMeasure (Vec p)) (H:Table p) (a r s:ℝ)
    (j:Fin p):Measurable (fun x:Rows n p=>protectedTest P H a r s x j):=by
  have m:Measurable (swing (n:=n) P H a):=by
    unfold swing
    simp only [contraction,gramDiff,Pi.sub_apply,raw,id_eq];fun_prop
  have h:Measurable (fun x:Rows n p=>linearTest P H a s x j):=by
    change Measurable (fun x:Rows n p=>|(∑i,x i j)/√n|-s/2*(coordinateEmpiricalSquare j x-1)+swing P H a x)
    unfold coordinateEmpiricalSquare;fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul m.abs))
    measurable_const h

theorem protected_cost (H:Table p) (a r s:ℝ) (P:ProbabilityMeasure (Vec p)):
    |(sample P n).real {x|∀j,linearTest P H a s x j≤s}-
      maskCDF (sample P n) univ (protectedTest P H a r s) s|≤
      (sample P n).real (hitBudget P H a r):=by
  let Y:Set (Rows n p):={x|∀j∈(univ:Finset (Fin p)),protectedTest P H a r s x j≤s}
  let X:Set (Rows n p):={x|∀j,linearTest P H a s x j≤s}
  have sub:X⊆Y:=by
    intro x hx j _
    unfold protectedTest;split
    · exact le_rfl
    · exact hx j
  have ys:Y⊆X∪hitBudget P H a r:=by
    intro x hy
    by_cases h:r < rootDim p*|swing P H a x|
    · exact Or.inr h
    exact Or.inl (fun j=>by simpa only [protectedTest,if_neg h] using hy j (mem_univ j))
  have e:=(measureReal_mono (μ:=sample P n) ys).trans (measureReal_union_le ..)
  change |(sample P n).real X-(sample P n).real Y|≤_
  rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono sub))]
  linarith only [e]

def activeTest (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (r s:ℝ)
    (x:Rows n p):Vec p :=
  protectedTest P (priceTable n P F univ s) (1/cubeDerivative P F s) r s x

theorem active_error (h:Parameters ν B η β M κ U u γ) (rp:0<r):
    ∃L:ℝ,0<L ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) →
    |signedError ν n P (curve F s)| ≤
      L*(logSize n p^3/n)+lawDistance n P F (activeTest n P F r s) s:=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  have eu:=h.eta_lt
  have mn:=h.moment
  obtain ⟨L,lp,err⟩:=linear_error h
  obtain ⟨_,b,_,bp,ctrl⟩:=shift_transfer h
  let W:=priceConst κ U η
  let G:=(W/b)^2
  have gn:0≤G:=sq_nonneg _
  have pn:0<sumBudget U η (exp 1):=exp_pos _
  refine ⟨L+M*G/r^2+(1+sumBudget U η (exp 1)),by positivity,?_⟩
  intro n p _ _ P F data fac s tc
  have orig:=Move.design data
  let H:=priceTable n P F univ s
  let Q:=cubeDerivative P F s
  have q:=(ctrl n p P F data fac s tc).1
  have t':curve F s∈Icc (η/2) (1-η/2):=
    ⟨by linarith only [ep,tc.1],by linarith only [ep,tc.2]⟩
  have pm:gramMass H≤W*logSize 1 p:=price_norm orig h.lower up F fac ep eu t' n
  have d:=(protected_cost H (1/Q) r s P).trans
    (hit_price (n:=n) orig mn gn (shifted_mass pm bp q) rp)
  have e:=sum_sieve (n:=n) orig fac up ep tc (activeTest n P F r s) (protected_meas _ _ _ _ _)
  have x:=err n p P F data fac s tc
  let y:=maskCDF (sample P n) univ (activeTest n P F r s) s
  have z:|linearCDF n P F s-curve F s|≤M*G/r^2*rate n p^2+
      (lawDistance n P F (activeTest n P F r s) s+(1+sumBudget U η (exp 1))*rate n p^2):=
    (abs_sub_le _ y _).trans (add_le_add d e)
  rw [←rate_squared] at x ⊢
  exact ((sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans x)).trans
    (add_le_add le_rfl z)).trans_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit.Moving
