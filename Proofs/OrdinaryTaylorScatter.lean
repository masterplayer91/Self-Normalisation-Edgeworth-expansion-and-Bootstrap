import SpectralTaylor
import OrdinaryRegularFit
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalPrice
def element {p:ℕ}(i j:Fin p):Entries p:=fun a b=>if a=i then (if b=j then 1 else 0) else 0

def coefs {p:ℕ}(L:(Entries p×ℝ)→L[ℝ]ℝ)(i j:Fin p):ℝ:=L (element i j,0)

theorem element_action {p:ℕ}(L:(Entries p×ℝ)→L[ℝ]ℝ)(W:Entries p):
    L (W,0)=∑i,∑j,coefs L i j*W i j:=by
  have eqn:((W,0):Entries p×ℝ)=∑i,∑j,(W i j) • (element i j,0):=by
    apply Prod.ext
    · ext a b;simp only [Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      have row(i):(∑j,W i j*element i j a b)=if a=i then W i b else 0:=by
        by_cases eqn:a=i <;> simp [element,eqn,mul_ite]
      simp_rw [row];simp
    · simp only [Prod.snd_sum,Prod.smul_snd,smul_zero,Finset.sum_const_zero]
  rw [eqn];simp only [map_sum,map_smul,smul_eq_mul];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;exact mul_comm _ _

theorem coefs_bound {p:ℕ}(L:(Entries p×ℝ)→L[ℝ]ℝ)(i j:Fin p):|coefs L i j|≤‖L‖:=by
  have b0:‖element i j‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro a
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro b
    unfold element;split_ifs <;> norm_num
  have b:‖((element i j,0):Entries p×ℝ)‖≤1:=by simpa only [Prod.norm_def,norm_zero,max_le_iff] using (And.intro b0 (show (0:ℝ)≤1 by norm_num))
  exact (L.le_opNorm _).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left b (norm_nonneg L))

def outer {p:ℕ}(m:Vec p):Entries p:=fun i j=>m i*m j

theorem scatter_taylor {p:ℕ}[NeZero p](R V:Entries p)(m:Vec p)(a t:ℝ)(j:Fin p)
    (D:Entries p:=V-R)(S:Entries p:=V-outer m)(L:(Entries p×ℝ)→L[ℝ]ℝ)
    (identD:D=V-R)(identS:S=V-outer m)
    {C B:ℝ}(cp:0≤C)(bp:0≤B)(m1:‖m‖≤1)(ss:1/4≤S j j)(vs:0≤V j j)
    (R0:fittedThreshold j (R,a)=t)(normL:‖L‖≤C)(radius:|upperScatterRadius (S,a)|≤B)
    (tay:|fittedThreshold j (S,a)-fittedThreshold j (R,a)-L (S-R,0)|≤C*‖S-R‖^2):
    |sqrt (V j j)*upperScatterRadius (S,a)-t-(∑i,∑k,coefs L i k*D i k)| ≤
      (3*C+2*B)*((∑i,∑k,D i k^2)+(∑i,m i^2)):=by
  have oB:‖outer m‖≤‖m‖^2:=by
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr;intro i
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr;intro k
    rw [Real.norm_eq_abs];dsimp only [outer];rw [abs_mul,sq]
    exact mul_le_mul (abs_coord _ _) (abs_coord _ _) (abs_nonneg _) (norm_nonneg m)
  have dv:S-R=D-outer m:=by rw [identD,identS];abel
  have opE:‖((outer m,0):Entries p×ℝ)‖≤‖m‖^2:=by rw [Prod.norm_def,norm_zero];exact max_le oB (sq_nonneg _)
  have lin:|L (outer m,0)|≤C*‖m‖^2:=(L.le_opNorm _).trans (mul_le_mul normL opE (norm_nonneg ((outer m,0):Entries p×ℝ)) cp)
  have msq:‖m‖^2≤‖m‖:=by nlinarith only [mul_le_mul_of_nonneg_left m1 (norm_nonneg m)]
  have shift:‖S-R‖^2≤2*(‖D‖^2+‖m‖^2):=by
    have opt:‖S-R‖≤‖D‖+‖m‖:=by rw [dv];exact (norm_sub_le ..).trans (add_le_add_left (oB.trans msq) _)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) opt 2,sq_nonneg (‖D‖-‖m‖)]
  have ad:S j j+(m j)^2=V j j:=by rw [identS];dsimp only [Pi.sub_apply,outer];ring
  have ust:1/2≤sqrt (S j j):=by apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp;rw [sq_sqrt (by linarith only [ss])];norm_num;linarith only [ss]
  have ps:0≤S j j:=by linarith only [ss]
  have sv:sqrt (S j j)≤sqrt (V j j):=sqrt_le_sqrt (by linarith only [ad,sq_nonneg (m j)])
  have root:|sqrt (V j j)-sqrt (S j j)|≤2*‖m‖^2:=by
    rw [abs_of_nonneg (sub_nonneg.mpr sv)]
    have add:(sqrt (V j j)-sqrt (S j j))*(sqrt (V j j)+sqrt (S j j))=(m j)^2:=by nlinarith only [sq_sqrt vs,sq_sqrt ps,ad]
    have q:1/2≤sqrt (V j j)+sqrt (S j j):=by linarith only [ust,sqrt_nonneg (V j j)]
    have orb:=mul_le_mul_of_nonneg_left q (sub_nonneg.mpr sv)
    have i:|m j|^2≤‖m‖^2:=pow_le_pow_left₀ (abs_nonneg _) (abs_coord m j) 2
    rw [sq_abs] at i;nlinarith only [add,orb,i]
  have delta:|(sqrt (V j j)-sqrt (S j j))*upperScatterRadius (S,a)|≤(2*‖m‖^2)*B:=by
    rw [abs_mul];exact mul_le_mul root radius (abs_nonneg _) (by positivity)
  have eL:L (S-R,0)=L (D,0)-L (outer m,0):=by rw [←map_sub];congr 1;apply Prod.ext dv; simp
  have idr:sqrt (V j j)*upperScatterRadius (S,a)-t-L (D,0)=
      ((sqrt (V j j)-sqrt (S j j))*upperScatterRadius (S,a))+
        (fittedThreshold j (S,a)-fittedThreshold j (R,a)-L (S-R,0)) - L (outer m,0):=by
    rw [eL,R0];dsimp only [fittedThreshold];ring
  have sm:‖m‖^2≤∑i,m i^2:=by
    obtain ⟨i,_,k⟩:=Finset.exists_max_image Finset.univ (fun i:Fin p=>|m i|) Finset.univ_nonempty
    have le:‖m‖≤|m i|:=(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun k'=>by simpa only [Real.norm_eq_abs] using k k' (Finset.mem_univ k'))
    exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans (by rw [sq_abs];exact Finset.single_le_sum (fun i _=>sq_nonneg (m i)) (Finset.mem_univ i))
  have sD:‖D‖^2≤∑i,∑k,D i k^2:=by
    obtain ⟨i,_,k⟩:=Finset.exists_max_image Finset.univ (fun i:Fin p=>‖D i‖) Finset.univ_nonempty
    have le:‖D‖≤‖D i‖:=(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j=>k j (Finset.mem_univ j))
    obtain ⟨j,_,q⟩:=Finset.exists_max_image Finset.univ (fun j:Fin p=>|D i j|) Finset.univ_nonempty
    have qq:‖D i‖≤|D i j|:=(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun l=>by simpa only [Real.norm_eq_abs] using q l (Finset.mem_univ l))
    apply (pow_le_pow_left₀ (norm_nonneg _) (le.trans qq) 2).trans;rw [sq_abs]
    exact (Finset.single_le_sum (f:=fun k=>D i k^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun a=>∑k,D a k^2) (fun a _=>Finset.sum_nonneg (fun b _=>sq_nonneg _)) (Finset.mem_univ i))
  rw [←element_action,idr]
  apply (abs_sub ..).trans;apply (add_le_add_right (abs_add_le ..) _).trans
  nlinarith only [delta,tay,lin,mul_le_mul_of_nonneg_left shift cp,mul_le_mul_of_nonneg_left sm cp,
    mul_le_mul_of_nonneg_left sD cp,mul_le_mul_of_nonneg_left sm bp,mul_nonneg bp (sq_nonneg ‖D‖),
    mul_le_mul_of_nonneg_left sD bp,mul_nonneg cp (sq_nonneg ‖D‖)]
end SelfNormalized.OrdinaryCLT
