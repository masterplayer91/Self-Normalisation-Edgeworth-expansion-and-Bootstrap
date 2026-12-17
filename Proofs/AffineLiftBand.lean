import VectorFiniteDamping
open MeasureTheory Real Complex Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Cramer ShiftedInversion EmpiricalFrequency

/-- Embed the signed frequencies of an actual coordinate subface into the
full polynomial lift, permitting arbitrary cross-products in the derivative. -/
def signedFreq {k d}(ι:Fin k ↪ Fin d)(ε z:V k):V d:=fun l=>∑j,if ι j=l then ε j*z j else 0

theorem signed_freq_apply {k d}(ι:Fin k ↪ Fin d)(ε z:V k)(j:Fin k):
    signedFreq ι ε z (ι j)=ε j*z j:=by simp [signedFreq,ι.injective.eq_iff]

theorem signed_freq_norm {k d}(ι:Fin k ↪ Fin d)(ε z:V k)(eq:∀i,|ε i|=1):
    ‖signedFreq ι ε z‖=‖z‖:=by
  have norm(i):‖signedFreq ι ε z (ι i)‖=‖z i‖:=by rw [signed_freq_apply,Real.norm_eq_abs,abs_mul,eq,one_mul,Real.norm_eq_abs]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr;intro l
    by_cases h:∃i,ι i=l
    · obtain ⟨i,rfl⟩:=h;rw [norm];exact norm_le_pi_norm z i
    · have hh(i):ι i≠l:=fun e=>h ⟨i,e⟩
      simp [signedFreq,hh]
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr;intro j
    rw [←norm j];exact norm_le_pi_norm _ _

def dualLoad {k d}(D:Fin k→V d)(z:V k):V d:=fun l=>∑j,z j*D j l

def fittedRows {k d Ω}(v:Fin d→Ω→ℝ)(ι:Fin k ↪ Fin d)(ε:V k)(h:ℝ)
    (D:Fin k→V d)(m:V d)(c:V k)(x:Ω):V k:=fun j=>
      ε j*v (ι j) x-c j-h*∑l,D j l*(v l x-m l)

theorem fitted_phase_exact {k d Ω}(v:Fin d→Ω→ℝ)(ι:Fin k ↪ Fin d)(ε:V k)(h:ℝ)
    (D:Fin k→V d)(m:V d)(c z:V k)(x:Ω):
    linLoad (fittedRows v ι ε h D m c) z x=
      (∑l,(signedFreq ι ε z-h • dualLoad D z) l*v l x)+
      h*(∑l,dualLoad D z l*m l)-(∑j,z j*c j):=by
  classical
  have sl:(∑l,signedFreq ι ε z l*v l x)=∑j,z j*(ε j*v (ι j) x):=by
    simp only [signedFreq,Finset.sum_mul];rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro j _
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true];ring
  have du(w:V d):(∑l,dualLoad D z l*w l)=∑j,z j*(∑l,D j l*w l):=by
    simp only [dualLoad,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm];simp only [mul_assoc]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,sl]
  rw [du (fun l=>v l x),du m]
  unfold linLoad fittedRows
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum];ring_nf
  try simp [mul_comm,mul_left_comm,mul_assoc,Finset.mul_sum,Finset.sum_sub_distrib]
  try ring

theorem dual_load_norm {k d}(D:Fin k→V d)(z:V k){J:ℝ}(Jp:0≤J)(ub:∀j l,|D j l|≤J):
    ‖dualLoad D z‖≤(k:ℝ)*J*‖z‖:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro l
  unfold dualLoad
  calc ‖∑j,z j*D j l‖≤∑j,‖z j*D j l‖:=norm_sum_le ..
       _ ≤∑_j:Fin k,‖z‖*J:=sum_le_sum fun j _=>by
         rw [norm_mul];exact mul_le_mul (norm_le_pi_norm _ _) (by simpa [Real.norm_eq_abs] using ub j l) (norm_nonneg _) (norm_nonneg _)
       _ =_:=by simp;ring

theorem fitted_vector_gap {k d Ω}[MeasurableSpace Ω](μ:Measure Ω)
    (v:Fin d→Ω→ℝ)(ι:Fin k ↪ Fin d)(ε:V k)(h:ℝ)(D:Fin k→V d)(m:V d)(c:V k)
    {J b R ρ:ℝ}(Jp:0≤J)(ub:∀j l,|D j l|≤J)(eq:∀j,|ε j|=1)
    (small:|h| *(k:ℝ)*J≤1/2)
    (gap:∀t∈PolynomialBandShift.band b R,‖∫x,liftedPhase v t x ∂μ‖≤ρ)
    (z:V k)(lo:2*b≤‖z‖)(hi:‖z‖≤R/2):
    ‖phi μ (linLoad (fittedRows v ι ε h D m c) z)‖≤ρ:=by
  let A:=signedFreq ι ε z
  let E:=h • dualLoad D z
  have a:‖A‖=‖z‖:=signed_freq_norm ι ε z eq
  have e:‖E‖≤‖z‖/2:=by
    unfold E;rw [norm_smul,Real.norm_eq_abs]
    have s:=mul_le_mul_of_nonneg_left (dual_load_norm D z Jp ub) (abs_nonneg h)
    nlinarith only [s,mul_le_mul_of_nonneg_right small (norm_nonneg z)]
  have lower:b≤‖A-E‖:=by
    have t:=norm_add_le (A-E) E
    rw [sub_add_cancel,a] at t;linarith
  have up:‖A-E‖≤R:=(norm_sub_le ..).trans (by linarith only [a,e,hi,norm_nonneg z])
  let w:=h*(∑l,dualLoad D z l*m l)-(∑j,z j*c j)
  have E'(x):Complex.exp (((linLoad (fittedRows v ι ε h D m c) z x:ℝ):ℂ)*Complex.I)=
      Complex.exp ((w:ℂ)*Complex.I)*liftedPhase v (A-E) x:=by
    unfold liftedPhase;rw [←Complex.exp_add];congr 1;rw [fitted_phase_exact];dsimp only [A,E,w];push_cast;ring
  unfold phi;simp_rw [E'];rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact gap _ ⟨lower,up⟩

#print axioms fitted_vector_gap
end SelfNormalized.EmpiricalCube
