import SelfNormalized.Section835Columns
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {x : Rows n p} {w : Fin n → ℝ} {J : Finset (Fin n)} {v : Fin n → ℝ}

def core (v : Fin n → ℝ) (H : ℝ) := univ.filter fun i => |v i| ≤ H

def coreOK (v : Fin n → ℝ) (H : ℝ) :=
  let I := core v H
  (n:ℝ)*7/8 ≤ (I.card:ℝ) ∧
  |∑ i ∈ I,v i| ≤ (n:ℝ)/16 ∧
  (n:ℝ)*7/8 ≤ ∑ i ∈ I,(v i)^2

def weightOK (v w : Fin n → ℝ) (H : ℝ) :=
  let I := core v H
  |∑ i ∈ I,w i| ≤ (n:ℝ)/16 ∧
  |∑ i ∈ I,w i * v i| ≤ (n:ℝ)/16 ∧
  |∑ i ∈ I,((w i)^2-1)| ≤ (n:ℝ)/16 ∧
  |∑ i ∈ I,((w i)^2-1)*v i| ≤ (n:ℝ)/16 ∧
  |∑ i ∈ I,((w i)^2-1)*(v i)^2| ≤ (n:ℝ)/16

theorem coreOK.table (c : coreOK v H) :
    GramTable (core v H) v (fun _ => 1) 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := c
  have nn := Nat.cast_nonneg (α:=ℝ) n
  constructor
  · simp only [one_mul];linarith only [nn,h₂]
  · simp only [one_pow,sum_const,nsmul_eq_mul,mul_one];linarith only [nn,h₀]
  · linarith only [nn,h₀]
  · simp only [one_mul];linarith only [nn,h₁]
  · simp only [one_pow,one_mul];linarith only [nn,h₁]
  · exact Or.inl rfl

theorem coreOK.table_w (c : coreOK v H) (h : weightOK v w H) (a : ℝ) :
    GramTable (core v H) v w a := by
  obtain ⟨h₀,h₁,h₂⟩ := c
  obtain ⟨a₀,a₁,a₂,a₃,a₄⟩ := h
  simp only [sub_mul,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at a₂ a₃ a₄
  have nn := Nat.cast_nonneg (α:=ℝ) n
  constructor
  · simp only [mul_pow];linarith only [nn,h₂,(abs_le.mp a₄).1]
  · linarith only [nn,h₀,(abs_le.mp a₂).1]
  · linarith only [nn,h₀]
  · linarith only [nn,a₁]
  · exact abs_le.mpr ⟨by linarith only [(abs_le.mp a₃).1,(abs_le.mp h₁).1],
      by linarith only [(abs_le.mp a₃).2,(abs_le.mp h₁).2]⟩
  · right;linarith only [nn,a₀]

theorem core_sub (x : Rows n p) (j : Fin p) (rn : 0 ≤ r) (cut : r*H^4 ≤ 1) :
    core (fun i => x i j) H ⊆ lightRows r x j := by
  intro i hi
  have z : |x i j| ≤ H := (mem_filter.mp hi).2
  have h := pow_le_pow_left₀ (abs_nonneg _) z 4
  rw [show |x i j|^4 = (x i j)^4 by rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]] at h
  exact mem_filter.mpr ⟨mem_univ _,(mul_le_mul_of_nonneg_left h rn).trans cut⟩

theorem direct_safe [NeZero n] (j : Fin p) (dn : 0 ≤ D)
    (eq : r = D^3/(n:ℝ)^2) (cut : r*H^4 ≤ 1) (bt : 1 ≤ B)
    (g : coreOK (fun i => x i j) H) :
    fittedSafe x x j D r B := by
  have rn : 0 ≤ r := eq.symm ▸ (show 0 ≤ D^3/(n:ℝ)^2 by positivity)
  have b := guarded g.table ((∑ i,x i j)/n) (fun i => by simpa using bt)
    (core_sub x j rn cut) (fun _ hi => (mem_filter.mp hi).2) dn eq
  have eqv : fitLine (fun i => x i j) (fun _ => 1) 0 ((∑ i,x i j)/n) =
      fun i => centered x i j := by funext i;simp [fitLine,centered]
  rw [eqv] at b
  exact b

theorem refitted_safe [NeZero n] (j : Fin p) (dn : 0 ≤ D)
    (eq : r = D^3/(n:ℝ)^2) (cut : r*H^4 ≤ 1) (bw : ∀ i, |w i| ≤ B)
    (g : coreOK (fun i => x i j) H) (h : weightOK (fun i => x i j) w H) :
    fittedSafe x (draw x w) j D r B := by
  have rn : 0 ≤ r := eq.symm ▸ (show 0 ≤ D^3/(n:ℝ)^2 by positivity)
  exact guarded (g.table_w h ((∑ i,x i j)/n)) ((∑ i,draw x w i j)/n) bw
    (core_sub x j rn cut) (fun _ hi => (mem_filter.mp hi).2) dn eq

#print axioms direct_safe
#print axioms refitted_safe
end OrdinaryWildThreeHalves.Calibration.Endpoints
