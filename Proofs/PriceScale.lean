import PriceRectangle
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification

def rescaleBox {p:ℕ}(I:Fin p→Set ℝ)(σ:ℝ)(i:Fin p):Set ℝ:=(fun x:ℝ=>σ*x) ⁻¹' I i
def scaled {p:ℕ}(σ:ℝ)(u:Vec p):Vec p:=fun i=>u i/σ
def factorMix {p:ℕ}(I:Fin p→Set ℝ)(A:M p):Vec p→ℝ:=
  mixtureBox (gamma p) I (fun i x=>A.mulVec x i)

theorem fbox_eq_mix {p:ℕ}(I:Fin p→Set ℝ)(A:M p):Fbox I A=factorMix I A:=by
  ext u;rw [Fbox,markAvg_mixture];simp [factorMix,mixtureBox,markedMixture,derivProduct,gd]

theorem actual_scaled {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(D A:M p){σ:ℝ}(sp:0<σ)
  (cov:D*D.transpose=(σ • A)*(σ • A).transpose+Matrix.diagonal (fun _:Fin p=>σ^2)):
  factorBox D I =fun u=>Fbox (rescaleBox I σ) A (scaled σ u):=by
  funext u
  rw [factorBox_as_mixture D (σ • A) sp cov I hi,fbox_eq_mix]
  simp only [Matrix.smul_mulVec_assoc,Pi.smul_apply,smul_eq_mul, mul_div_cancel_left₀ _ sp.ne']
  rfl

theorem actual_scaled_word {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(D A:M p){σ:ℝ}(sp:0<σ)
  (cov:D*D.transpose=(σ • A)*(σ • A).transpose+Matrix.diagonal (fun _:Fin p=>σ^2))
  (w:List (Fin p))(u:Vec p):
   ddWord (factorBox D I) w u = σ⁻¹^w.length*ddWord (Fbox (rescaleBox I σ) A) w (scaled σ u):=by
  rw [actual_scaled I hi D A sp cov, fbox_eq_mix]
  exact scaled_mixture_word (gamma p) (rescaleBox I σ) (fun i=>(measurable_const.mul measurable_id) (hi i))
    (fun i x=>A.mulVec x i) (fun i=>by unfold Matrix.mulVec dotProduct;fun_prop) σ w u

theorem arbitrary_scale_price {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(A B:M (p+1))
    {σ:ℝ}(sp:0<σ)(u:Vec (p+1))(D:ℝ→M (p+1))
    (cov:∀t,D t*(D t).transpose=(σ • (A+t • B))*(σ • (A+t • B)).transpose+Matrix.diagonal (fun _=>σ^2)):
    HasDerivAt (fun t=>factorBox (D t) I u)
      ((∑i,∑j,(σ^2*(B*A.transpose+A*B.transpose) i j)*ddWord (factorBox (D 0) I) [i,j] u)/2) 0:=by
  let J:=rescaleBox I σ
  have jM(i):MeasurableSet (J i):=(measurable_const.mul measurable_id) (hi i)
  have cb:D 0*(D 0).transpose=(σ • A)*(σ • A).transpose+Matrix.diagonal (fun _=>σ^2):=by simpa using cov 0
  have e(i j:Fin (p+1)):(σ^2*(B*A.transpose+A*B.transpose) i j)*ddWord (factorBox (D 0) I) [i,j] u=
      (B*A.transpose+A*B.transpose) i j*ddWord (Fbox J A) [i,j] (scaled σ u):=by
    rw [actual_scaled_word I hi (D 0) A sp cb];simp only [List.length_cons,List.length_nil,Nat.zero_add]
    change (σ^2*_)*(σ⁻¹^2*_)=_;field_simp [sp.ne'];dsimp [J];ring
  simp_rw [e,actual_scaled I hi _ _ sp (cov _)]
  exact box_price J jM A B _
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.arbitrary_scale_price
