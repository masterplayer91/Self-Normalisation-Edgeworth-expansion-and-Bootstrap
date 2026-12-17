import FixedGaussianBudget
open MeasureTheory Set Real Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments CutProjection RowCoefficient

def coeffCost (k:ℕ) (M:ℝ) := ((k:ℝ)+1)^3*(3*(1+M))+((k:ℝ)+1)^2+1
def rowPrefactor(k:ℕ)(M:ℝ):ℝ:=(24+136*exp (2*k)/24)*(1+k*M)*(k:ℝ)^8
def finalCost(k:ℕ)(M:ℝ):ℝ:=1+3*rowPrefactor k M+6*(coeffCost k M)^2

private theorem numeric_lift {n r b C A D Z:ℝ} (n1:1≤n) (rp:0<r) (r1:r≤1) (scale:n*r^2=1)
    (b0:0≤b) (bLo:r^2≤b) (C0:0≤C) (A0:0≤A) (Z1:1≤Z) (D0:0≤D)
    (dr:n*D≤C*b*Z^8) {Q P:ℂ} (qbd:‖Q‖≤A*Z^2) (pbd:‖P‖≤A*Z^3)
    (ready:16*(1+3*C+6*A^2)*b*Z^8≤1):
    let K:=(r:ℂ)*P;let B:=(r:ℂ)^2*Q+(r:ℂ)^2*K;let F:=1+3*C+6*A^2
    ‖B‖+D≤1/2 ∧ n*(D+(‖B‖+D)^2)≤ F*b*Z^8 ∧ n*(D+(‖B‖+D)^2)≤1 ∧
      ‖K‖^2≤F*b*Z^8 ∧ ‖K‖≤1 :=by
  intro K B F
  let V:=b*Z^8
  have Z0:0≤Z:=by linarith
  have v0:0≤V:=mul_nonneg b0 (pow_nonneg Z0 _)
  have fn:0≤F:=by dsimp [F];positivity
  have fine : F*V≤1/16:=by dsimp [F,V];linarith only [ready]
  have cF:C≤F:=by dsimp [F];linarith [sq_nonneg A]
  have aF:A^2≤F:=by dsimp [F];linarith [sq_nonneg A]
  have n0:0≤n:=by linarith
  have drV : n*D≤C*V := by simpa only [V,mul_assoc] using dr
  have smallD : n*D ≤ 1/16 := drV.trans ((mul_le_mul_of_nonneg_right cF v0).trans fine)
  have dsm:D≤1/16:=(le_mul_of_one_le_left D0 n1).trans smallD
  have d1:D≤1:=dsm.trans (by norm_num)
  have w (j:ℕ) (hj:j≤8):r^2*Z^j≤V:=mul_le_mul bLo (pow_le_pow_right₀ Z1 hj) (pow_nonneg Z0 _) b0
  have kbd:‖K‖≤r*(A*Z^3):=by dsimp [K];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp];exact mul_le_mul_of_nonneg_left pbd rp.le
  have kbn:=pow_le_pow_left₀ (norm_nonneg K) kbd 2
  have kb:‖K‖^2≤A^2*V:= kbn.trans (by nlinarith only [mul_le_mul_of_nonneg_left (w 6 (by decide)) (sq_nonneg A)])
  have kbf:=kb.trans (mul_le_mul_of_nonneg_right aF v0)
  have k1:‖K‖≤1:=by
    have e:=kbf.trans fine
    by_contra! bad;have :=(show (1:ℝ)^2<‖K‖^2 from pow_lt_pow_left₀ bad (by norm_num) (by decide));linarith
  have qsq:=pow_le_pow_left₀ (norm_nonneg Q) qbd 2
  have r4:r^4≤r^2:=by simpa only [←pow_mul] using (show (r^2)^2≤r^2 from pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ rp.le r1) (by decide))
  have nq: n*(r^2*‖Q‖)^2≤A^2*V :=by
    calc n*(r^2*‖Q‖)^2 = r^2*‖Q‖^2 :=by linear_combination r^2*‖Q‖^2*scale
         _ ≤ r^2*(A*Z^2)^2 :=mul_le_mul_of_nonneg_left qsq (sq_nonneg r)
         _ ≤ _ :=by nlinarith only [mul_le_mul_of_nonneg_left (w 4 (by decide)) (sq_nonneg A)]
  have nk:n*(r^2*‖K‖)^2≤A^2*V:=by
    calc n*(r^2*‖K‖)^2=r^2*‖K‖^2:=by linear_combination r^2*‖K‖^2*scale
         _≤‖K‖^2:=mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ rp.le r1)
         _≤_:=kb
  have bs:‖B‖≤r^2*‖Q‖+r^2*‖K‖:=by
    apply (norm_add_le ..).trans_eq;rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have b2:=pow_le_pow_left₀ (norm_nonneg _) bs 2
  have diff:=sq_nonneg (r^2*‖Q‖-r^2*‖K‖)
  have nB:n*‖B‖^2≤4*A^2*V:=by nlinarith only [nq,nk,mul_le_mul_of_nonneg_left b2 n0,mul_nonneg n0 diff]
  have Zsum: n*(‖B‖+D)^2 ≤6*A^2*V+2*C*V:=by
    have nda:=mul_le_mul_of_nonneg_left (show D^2≤D from pow_le_of_le_one D0 d1 (by decide)) n0
    have direct: (‖B‖+D)^2≤(3/2)*‖B‖^2+3*D^2:=by nlinarith [sq_nonneg (‖B‖-2*D)]
    -- A symmetric bound uses four row powers; keep the sum after normalizing
    -- the fourth derivative constant.
    have split:(‖B‖+D)^2≤3*(r^2*‖Q‖)^2+3*(r^2*‖K‖)^2+3*D^2:=by
      have add:=pow_le_pow_left₀ (add_nonneg (norm_nonneg _) D0) (add_le_add_right bs D) 2
      nlinarith only [add,sq_nonneg (r^2*‖Q‖-r^2*‖K‖),sq_nonneg (r^2*‖Q‖-D),sq_nonneg (r^2*‖K‖-D)]
    -- Keeping a quarter in the smallness requirement gives 3D² ≤ 2D.
    dsimp only [V] at *
    nlinarith only [mul_le_mul_of_nonneg_left split n0,nq,nk,dr,mul_nonneg n0 (mul_nonneg D0 (sub_nonneg.mpr dsm)),mul_nonneg n0 D0]
  have eta:n*(D+(‖B‖+D)^2)≤F*V:=by
    dsimp [F];nlinarith only [drV,Zsum,v0]
  have total:n*(D+(‖B‖+D)^2)≤1:=eta.trans (fine.trans (by norm_num))
  have bd:(‖B‖+D)^2≤1/16:=by
    have total2:=eta.trans fine
    exact (le_mul_of_one_le_left (sq_nonneg _) n1).trans (by nlinarith only [total2,mul_nonneg n0 D0])
  have bsmall:‖B‖+D≤1/2:=by
    by_contra! bad;have :=(show (1/2:ℝ)^2<(‖B‖+D)^2 from pow_lt_pow_left₀ bad (by norm_num) (by decide));linarith
  exact ⟨bsmall,by simpa only [V,mul_assoc] using eta,total,by simpa only [V,mul_assoc] using kbf,k1⟩

/-- Purely population central transform estimate at the adaptive cutoff. -/
theorem fixed_numeric_band {p n:ℕ} (hn:0<n) (P:RowLaw p) (J:Finset (Fin p)) (ne:J.Nonempty) (t:Vec p) (z:Fin p→ℂ)
    {q M τ r h Y:ℝ} (hq:3≤q) (q4:q≤4) (m0:0≤M) (mom:momentBound P q M) (std:standardRows P)
    (τ1:1≤τ) (r0:0<r) (r1:r≤1) (h1:1≤h) (y1:1≤Y) (scale:(n:ℝ)*r^2=1)
    (tx:∀i∈J,0≤t i ∧ t i≤h) (zr:∀i∈J,abs ((z i).re)≤h) (zb:∀i∈J,‖z i‖≤h*Y) (hτ:r*h*τ=1)
    (rho:∀i∈J,∀j∈J,|correl P i j|≤1) :
    let Q:=refQuad P J z;let K:=(r:ℂ)*firstTerm P J t z
    let F:=∫x,Complex.exp (tangent J τ r t z x) ∂(P:Measure (Vec p))
    let v:=(n:ℝ)*r^q*(h*Y)^8
    let A:=finalCost J.card M
    16*A*v≤1 → ‖F^n-Complex.exp Q*(1+K)‖≤exp Q.re*((2*exp 1+1)*A*v) :=by
  intro Q K F v A ready
  let Z:=h*Y
  let b:=(n:ℝ)*r^q
  let C:=rowPrefactor J.card M
  let Kc:=coeffCost J.card M
  let B:=(r:ℂ)^2*Q+(r:ℂ)^2*K
  let D:=rowCost J.card M Y τ q
  have n1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have hp:0<h:=by linarith
  have y0:0≤Y:=by linarith
  have Z1:1≤Z:=one_le_mul_of_one_le_of_one_le h1 y1
  have z0:0≤Z:=by linarith
  have k0:0≤(J.card:ℝ):=Nat.cast_nonneg _
  have C0:0≤C:=by dsimp [C,rowPrefactor];positivity
  have K0:0≤Kc:=by dsimp [Kc,coeffCost];positivity
  have D0:0≤D:=by dsimp [D,rowCost];positivity
  have b0:0≤b:=by dsimp [b];positivity
  have bLo:r^2≤b:=by
    have t:=rpow_le_rpow_of_exponent_ge r0 r1 q4
    have t' : r^(4:ℕ)≤r^q := by simpa only [←rpow_natCast r 4, Nat.cast_ofNat] using t
    calc r^2=(n:ℝ)*r^4:=by linear_combination -r^2*scale
         _≤b:=mul_le_mul_of_nonneg_left t' (Nat.cast_nonneg _)
  have dr:(n:ℝ)*D≤C*b*Z^8:=by
    have rn:τ^(-q)=(r*h)^q:=by rw [rpow_neg (by linarith only [τ1]:0≤τ),←inv_rpow (by linarith only [τ1]:0≤τ),show τ⁻¹=r*h from (eq_inv_of_mul_eq_one_left hτ).symm]
    have h8:h^q≤h^8:=by rw [←rpow_natCast h 8];apply rpow_le_rpow_of_exponent_le h1;norm_num;linarith
    dsimp only [D,rowCost,C,rowPrefactor,b,Z];rw [rn,mul_rpow r0.le hp.le]
    have larg:=mul_le_mul_of_nonneg_left h8 (show 0≤(n:ℝ)*(24+136*exp (2*J.card)/24)*(1+J.card*M)*(J.card:ℝ)^8*Y^8*r^q by positivity)
    nlinarith only [larg]
  have sBd:=dependent_coeff_budget P J ne t z hq mom m0 z0 zb
    (fun i hi=>by rw [abs_of_nonneg (tx i hi).1];exact (tx i hi).2.trans (le_mul_of_one_le_right hp.le y1)) rho
  have zq:‖Q‖≤Kc*Z^2:=sBd.1.trans (mul_le_mul_of_nonneg_right (by dsimp [Kc,coeffCost];nlinarith [mul_nonneg (pow_nonneg (show 0≤(J.card:ℝ)+1 by positivity) 3) (show 0≤3*(1+M) by positivity)]) (sq_nonneg Z))
  have zp:‖firstTerm P J t z‖≤Kc*Z^3:=sBd.2.trans (mul_le_mul_of_nonneg_right (by dsimp [Kc,coeffCost];linarith [sq_nonneg ((J.card:ℝ)+1)]) (pow_nonneg z0 _))
  obtain ⟨realC,η,η1,k2,k1⟩:=numeric_lift n1 r0 r1 scale b0 bLo C0 K0 Z1 D0 dr zq zp (by simpa only [A,finalCost,v,Z,b,C,Kc,mul_assoc] using ready)
  have res:=tangent_nfold n P J ne t z hq q4 mom std τ1 r0 h1 y1 scale tx zr zb hτ realC η1 k1
  apply res.trans;apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have η' : (n:ℝ)*(D+(‖B‖+D)^2)≤A*v := by simpa only [A,v,b,Z,finalCost,C,Kc,mul_assoc] using η
  have k2' : ‖K‖^2≤A*v := by simpa only [A,v,b,Z,finalCost,C,Kc,mul_assoc] using k2
  nlinarith only [mul_le_mul_of_nonneg_left η' (show 0≤2*exp 1 by positivity),k2']

end SelfNormalized.FixedDimension
