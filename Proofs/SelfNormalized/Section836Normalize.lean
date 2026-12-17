import SelfNormalized.Section836Tilted

open Real MeasureTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves
-- Unchanged definitions at the historical analytic interface.
def tangentTaylorConstant (b:ℝ):ℝ:=(4+exp 1)*exp 1+exp b+5
def blockFourth {n p k:ℕ} (J:Fin k→Fin p) (x:Rows n p):ℝ:=(∑j,∑i,x i (J j)^4)/(n:ℝ)
namespace EvenFit
def K : ℝ := 2 + (exp 1 + 4 + tangentTaylorConstant 2) * exp 1
variable {n k p:ℕ}
abbrev Table (k:ℕ) := Fin k → Fin k → ℝ
def total (R:Table k) : ℝ := ∑ j,∑ l,R j l^2
def outer (m:Vec k) : Table k := fun j l=>m j*m l
def av (J:Fin k→Fin p) (x:Rows n p) : Vec k := fun j=>(∑i,x i (J j))/(n:ℝ)
def raw (J:Fin k→Fin p) (x:Rows n p) : Table k :=
  fun j l=>(∑i,x i (J j)*x i (J l))/(n:ℝ)
def pop (J:Fin k→Fin p) (P:ProbabilityMeasure (Vec p)) : Table k :=
  fun j l=>∫y,y (J j)*y (J l) ∂(P:Measure (Vec p))
def fourthCoef (k:ℕ) (U:ℝ) :=
  (K+K^2*(U^2*(2*(k:ℝ))))*U^4*16*k
def width (U:ℝ) (R:Table k) (J:Fin k→Fin p) (x:Rows n p) :=
  (fourthCoef k U/n)*blockFourth J x+
  (2+16*U^4)*total (raw J x - R)+(16*U^2)*energy (av J x)
namespace One.Refit
def price:=exp 1*(exp 1+20)
theorem price_pos:0<price:=by unfold price;positivity
def polyCost (B:ℝ) (a b:ℂ):=‖a‖*(B^2+1)+‖b‖*(B^3+1)
end One.Refit
end EvenFit
end OrdinaryWildThreeHalves
end

open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {x y : Rows n p} {J : Finset (Fin p)}
variable {V Z : ℝ}
def ordered (J : Finset (Fin p)) : Fin J.card ↪ Fin p := (J.orderEmbOfFin rfl).toEmbedding

theorem ordered_sum (J : Finset (Fin p)) (g : Fin p → ℝ) :
    ∑ j,g (ordered J j) = ∑ i ∈ J,g i := by
  calc
    _ = ∑ i ∈ univ.image (J.orderEmbOfFin rfl),g i :=
      (sum_image (fun _ _ _ _ e => (J.orderEmbOfFin rfl).injective e)).symm
    _ = _ := by
      apply congrArg (fun T : Finset (Fin p) => ∑ i ∈ T,g i)
      ext i
      have h := congrArg (fun T : Finset (Fin p) => i ∈ T) (J.image_orderEmbOfFin_univ rfl)
      simp only [mem_image,mem_univ,true_and,eq_iff_iff] at h ⊢
      exact h

theorem block_four (J : Finset (Fin p)) (y : Rows n p) :
    blockFourth (ordered J) y = blockPower y J/n :=
  congrArg (fun z : ℝ => z/n) (ordered_sum J (rowFourth y))

theorem block_gram (P : ProbabilityMeasure (Fin p → ℝ)) (J : Finset (Fin p)) (y : Rows n p) :
    EvenFit.total (EvenFit.raw (ordered J) y - EvenFit.pop (ordered J) P) =
    gramSquare P y J := by
  change (∑ j,∑ l,(crossTotal y (ordered J j) (ordered J l)/n -
    correl P (ordered J j) (ordered J l))^2) = _
  unfold gramSquare
  refine Eq.trans ?_ (ordered_sum J (fun j =>
    ∑ l ∈ J,(crossTotal y j l/n-correl P j l)^2))
  exact sum_congr rfl (fun j _ => ordered_sum J
    (fun l => (crossTotal y (ordered J j) l/n-correl P (ordered J j) l)^2))

theorem width_eq (P : ProbabilityMeasure (Fin p → ℝ)) (J : Finset (Fin p)) (y : Rows n p)
    (V : ℝ) :
    EvenFit.width V (EvenFit.pop (ordered J) P) (ordered J) y =
      width J.card EvenFit.K V (blockPower y J) n (gramSquare P y J) (meanSquare y J) := by
  have av : OrdinaryWildThreeHalves.energy (EvenFit.av (ordered J) y) = meanSquare y J :=
    ordered_sum J (fun j => (rawTotal y j/n)^2)
  rw [EvenFit.width,block_four,block_gram,av,EvenFit.fourthCoef,width]
  ring

open EvenFit.One.Refit (polyCost)
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
theorem mark_eq (l α B : ℝ) (x : Rows n p) :
    (∑ i,polyCost B ((α:ℂ)*(markQuad w l x i:ℂ))
      ((α:ℂ)*(markCube w l x i:ℂ)) ^2) =
      ∑ i,markRadius w B l α x i ^ 2 := by
  simp only [polyCost,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,markRadius]

#print axioms width_eq
#print axioms mark_eq
end OrdinaryWildThreeHalves.Calibration.Endpoints
