import FixedRow
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments RowCoefficient

private theorem abc (a b c:ℝ) (ha:0≤a) (hb:0≤b) (hc:0≤c):
    a*b*c≤a^3+b^3+c^3:=by
  have x (u v w:ℝ) (un:0≤u) (vn:0≤v) (wn:0≤w) (v1:v≤u) (w1:w≤u):v*w*u≤u^3:=
    (mul_le_mul_of_nonneg_right (mul_le_mul v1 w1 wn un) un).trans_eq (by ring)
  rcases le_total a b with h|h
  · rcases le_total c b with ii|ii
    · nlinarith only [x b a c hb ha hc h ii,pow_nonneg ha 3,pow_nonneg hc 3]
    · nlinarith only [x c a b hc ha hb (h.trans ii) ii,pow_nonneg ha 3,pow_nonneg hb 3]
  · rcases le_total c a with ii|ii
    · nlinarith only [x a b c ha hb hc h ii,pow_nonneg hb 3,pow_nonneg hc 3]
    · nlinarith only [x c a b hc ha hb ii (h.trans ii),pow_nonneg ha 3,pow_nonneg hb 3]

theorem third_bound {p} (P:RowLaw p) {q M:ℝ} (hq:3≤q) (mom:momentBound P q M) (i j k:Fin p) :
    |third P i j k|≤3*(1+M) :=by
  let μ:Measure (Vec p):=P
  have hs:=cubicMomentBound P hq mom
  have ii(l:Fin p):Integrable (fun x:Vec p=>|x l|^3) μ:=by simpa only [show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast] using (hs l).1
  have bb(l:Fin p):(∫x:Vec p,|x l|^3 ∂μ)≤1+M:=by simpa only [show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast] using (hs l).2
  have u:=((ii i).add (ii j)).add (ii k)
  have maj(x:Vec p): |x i*x j*x k|≤ |x i|^3+|x j|^3+|x k|^3 :=by
    rw [abs_mul,abs_mul];exact abc _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have r:=(norm_integral_le_of_norm_le (f:=fun x:Vec p=>x i*x j*x k) u (ae_of_all μ maj))
  change |∫x:Vec p,x i*x j*x k ∂μ|≤_
  rw [Real.norm_eq_abs] at r
  change _ ≤ ∫x:Vec p,|x i|^3+|x j|^3+|x k|^3 ∂μ at r
  have iij:Integrable (fun x:Vec p=>|x i|^3+|x j|^3) μ:=(ii i).add (ii j)
  rw [integral_add iij (ii k),integral_add (ii i) (ii j)] at r
  linarith [bb i,bb j,bb k]

private theorem sum_norm {p} (J:Finset (Fin p)) (f:Fin p→ℂ) {H:ℝ} (hh:∀i∈J,‖f i‖≤H):
    ‖∑i∈J,f i‖≤J.card*H:= (norm_sum_le ..).trans (by simpa using Finset.sum_le_sum hh)

theorem dependent_coeff_budget {p} (P:RowLaw p) (J:Finset (Fin p)) (ne:J.Nonempty)
    (t:Vec p) (z:Fin p→ℂ) {q M Z:ℝ} (hq:3≤q) (mom:momentBound P q M) (m0:0≤M) (Z0:0≤Z)
    (hv:∀i∈J,‖z i‖≤Z) (ht:∀i∈J,|t i|≤Z) (rho:∀i∈J,∀j∈J,|correl P i j|≤1):
    let k:ℝ:=J.card
    ‖refQuad P J z‖≤k^2*Z^2 ∧ ‖firstTerm P J t z‖≤(k+1)^3*(3*(1+M))*Z^3 :=by
  intro k
  let K:=3*(1+M)
  have K0:0≤K:=by dsimp [K];positivity
  have k1:1≤k:=by dsimp [k];exact_mod_cast Finset.card_pos.mpr ne
  have k0:0≤k:=Nat.cast_nonneg _
  have mul2(i j:Fin p) (u v:ℝ) (hu:‖z i‖≤u) (hv:‖z j‖≤v): ‖z i*z j‖≤u*v:=by rw [norm_mul];exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  have rp (i j:Fin p) (hi:i∈J) (hj:j∈J):‖z i*z j*(correl P i j:ℂ)‖≤Z^2:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mul2 _ _ _ _ (hv _ hi) (hv _ hj)) (rho _ hi _ hj) (abs_nonneg _) (mul_nonneg Z0 Z0)).trans_eq (by ring)
  have tp (i j k:Fin p) (hi:i∈J) (hj:j∈J) (hk:k∈J):
      ‖z i*z j*z k*(third P i j k:ℂ)‖≤Z^3*K:=by
    have u:=mul2 _ _ _ _ (hv _ hi) (hv _ hj)
    have v:=mul_le_mul u (hv _ hk) (norm_nonneg _) (mul_nonneg Z0 Z0)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul]
    exact (mul_le_mul v (third_bound P hq mom _ _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have sp (i j:Fin p) (hi:i∈J) (hj:j∈J): ‖z i*z j*(t j:ℂ)*(third P i j j:ℂ)‖≤Z^3*K:=by
    have u:=mul2 _ _ _ _ (hv _ hi) (hv _ hj)
    have v:=mul_le_mul u (ht _ hj) (abs_nonneg _) (mul_nonneg Z0 Z0)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul v (third_bound P hq mom _ _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have qbd:=sum_norm J _ (fun i hi=>sum_norm J _ (fun j hj=>rp i j hi hj))
  have tbd:=sum_norm J _ (fun i hi=>sum_norm J _ (fun j hj=>sum_norm J _ (fun l hl=>tp i j l hi hj hl)))
  have sbd:=sum_norm J _ (fun i hi=>sum_norm J _ (fun j hj=>sp i j hi hj))
  change _≤k*(k*Z^2) at qbd
  change _≤k*(k*(Z^3*K)) at sbd
  change _≤k*(k*(k*(Z^3*K))) at tbd
  constructor
  · unfold refQuad;rw [norm_div];norm_num;nlinarith only [qbd,mul_nonneg (sq_nonneg k) (sq_nonneg Z)]
  · unfold firstTerm;apply (norm_sub_le ..).trans;rw [norm_div,norm_div];norm_num
    change _ ≤ (k+1)^3*K*Z^3
    have u:0≤Z^3*K:=by positivity
    nlinarith only [sbd,tbd,mul_nonneg u k0,mul_nonneg u (sq_nonneg k),mul_nonneg u (pow_nonneg k0 3), u]

/-- The real part of the full, mixed complex quadratic form on the fixed unit contour. -/
theorem quadratic_damping {p} (P:RowLaw p) {κ K:ℝ} (sp:spectralBounds P κ K) (v:Vec p) :
    (refQuad P Finset.univ (fun i=>1+(v i:ℂ)*Complex.I)).re≤(K*p-κ*∑i,(v i)^2)/2 :=by
  have lo:=(sp v).1;have hi:=(sp (fun _=>1)).2
  simp only [one_pow,one_mul,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  unfold refQuad
  simp only [Finset.mem_univ,Finset.sum_const_zero,Complex.div_ofNat_re,Complex.re_sum,Complex.mul_re,
    Complex.one_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_im,
    Complex.mul_im,Complex.one_im,mul_zero,zero_mul,mul_one,one_mul,zero_sub,sub_zero,add_zero,
    zero_add,sub_mul,add_zero,Finset.sum_sub_distrib]
  have eq: (∑i,∑j,v i*v j*correl P i j)=(∑i,∑j,v i*correl P i j*v j):=by
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  linarith
end SelfNormalized.FixedDimension
