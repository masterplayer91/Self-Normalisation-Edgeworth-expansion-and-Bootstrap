import SelfNormalized.Section817MotionGap
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open Section813
open SelfNormalized.Specification (projectedGap)
variable {p k m n:ℕ}
variable {P:ProbabilityMeasure (Vec p)} {L b ρ:ℝ}

def projection (J:Fin k ↪ Fin p) (u v:Vec k) (y:Vec p):=
    ∑j,(u j*y (J j)+v j*(y (J j))^2)

theorem project_chf (cr:projectedGap P m b ρ) (J:Fin k ↪ Fin p)
    (kp:0<k) (km:k≤m) (u v:Vec k) (r:ℝ) (br:b≤|r| *√(energy u)) (bp:0<b) :
    ‖chf ((P:Measure (Vec p)).map (projection J u v)) r‖≤ρ := by
  let S:=univ.map J
  let U:=Function.extend J (fun i=>r*u i) (fun _=>0)
  let V:=Function.extend J (fun i=>r*v i) (fun _=>0)
  have sm:S.card=k:=by simp [S]
  have gap:b^2≤∑j∈S,((U j)^2+(V j)^2):=by
    simp only [S,sum_map,U,V,J.injective.extend_apply]
    refine (pow_le_pow_left₀ bp.le br 2).trans ?_
    rw [mul_pow,sq_abs,sq_sqrt (e_non u),energy,mul_sum]
    apply sum_le_sum;intro j _
    rw [mul_pow];exact le_add_of_nonneg_right (sq_nonneg _)
  have e:=cr S (card_pos.mp (by omega)) (by omega) U V gap
  let R:=∑j,r*v j
  have f:Measurable (projection J u v):=by unfold projection;fun_prop
  have g:Measurable (fun t:ℝ=>Complex.exp (↑(r*t)*Complex.I)):=by fun_prop
  have id(y:Vec p):Complex.exp (Complex.I*((∑j∈S,(U j*y j+V j*(y j^2-1)):ℝ):ℂ)) =
      Complex.exp ((-R:ℝ)*Complex.I)*Complex.exp ((r*projection J u v y:ℝ)*Complex.I):=by
    have he:(∑j∈S,(U j*y j+V j*(y j^2-1)))= -R + r*projection J u v y:=by
      simp only [S,sum_map,U,V,J.injective.extend_apply,R,projection,mul_sum,←sum_neg_distrib,
        ←sum_add_distrib]
      apply sum_congr rfl;intro j _;ring
    rw [he,←Complex.exp_add,Complex.ofReal_add];ring_nf
  simp_rw [id] at e
  rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul] at e
  unfold chf
  rw [integral_map f.aemeasurable g.aestronglyMeasurable]
  exact e

def imag (t:ℝ):ℂ:=(t:ℂ)*Complex.I
def imagVec (t:Vec k):Fin k→ℂ:=fun j=>imag (t j)

theorem imag_re (t:ℝ):(imag t).re=0:=by simp [imag]
theorem imag_unit (t:ℝ):‖Complex.exp (imag t)‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem imag_norm (t:ℝ):‖imag t‖=|t|:=by simp [imag,norm_mul]

def linear (n:ℕ) (ε:ℝ) (t:Vec k) : Vec k:=fun j=>ε*t j/√n
def quadPart (n:ℕ) (s:ℝ) (t:Vec k) : Vec k:=fun j=> -s*t j/(2*n)
def rowMode (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s:ℝ) (t:Vec k) (y:Vec p) :=
  Complex.exp ((ε:ℂ)*Z n (imagVec t) J y - Dq n (imagVec t) s J y)

theorem energy_linear (n:ℕ) {ε:ℝ} (he:ε^2=1) (t:Vec k):
    energy (linear n ε t)=energy t/n := by
  simp only [energy,linear,div_pow,mul_pow,he,one_mul,sq_sqrt (Nat.cast_nonneg _),←sum_div]

theorem row_identity (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s:ℝ) (t:Vec k) (y:Vec p):
    rowMode n ε J s t y =
      Complex.exp (imag (projection J (linear n ε t) (quadPart n s t) y)):= by
  have sqn:(√(n:ℝ):ℂ)^2=(n:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  unfold rowMode
  congr 1
  simp only [Z,Dq,linearWave,quadraticWave,imagVec,imag,projection,linear,quadPart,rawBlockRow,
    Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_natCast,mul_sum,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [div_pow,sqn]
  ring

end OrdinaryWildThreeHalves.EvenFit.Motion
