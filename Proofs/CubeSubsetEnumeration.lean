import RawCubeFaces
open MeasureTheory Real Finset Set
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Experiments Specification
open ProjectedSandwich (factorLaw event)

def sel {p}(J:Finset (Fin p)):Fin (Fintype.card J)↪Fin p:=
  (Fintype.equivFin J).symm.toEmbedding.trans (Function.Embedding.subtype _)

def signs {p}(J:Finset (Fin p))(e:J→Bool):V (Fintype.card J):=
  fun i=>signValue (e ((Fintype.equivFin J).symm i))

theorem sign_abs (b:Bool):|signValue b|=1:=by cases b <;>norm_num [signValue]

theorem signs_flip {p}(J:Finset (Fin p))(e:J→Bool)(i):
    signs J (flipSign e) i= -signs J e i:=by
  dsimp [signs,flipSign];cases e ((Fintype.equivFin J).symm i)<;>norm_num [signValue]

theorem flip_twice {J:Type*}(e:J→Bool): flipSign (flipSign e)=e:=by funext i;simp [flipSign]

theorem signHit_reindex {Ω p}(U G:Ω→V p)(J:Finset (Fin p))(e:J→Bool):
   signHit U G J e={x|∀i:Fin (Fintype.card J),G x (sel J i)<signs J e i*U x (sel J i)}:=by
  ext x;constructor
  · intro h i;exact h ((Fintype.equivFin J).symm i)
  · intro h i;simpa [sel,signs] using h ((Fintype.equivFin J) i)

theorem conjunction_cost {Ω I:Type*}[MeasurableSpace Ω][Fintype I](μ:Measure Ω)[IsFiniteMeasure μ]
    (A B:I→Set Ω){ε:ℝ}(cf:∀i,μ.real (A i ∆ B i)≤ε):
    |μ.real {x|∀i,x∈A i}-μ.real {x|∀i,x∈B i}|≤(Fintype.card I:ℝ)*ε:=by
  classical
  have inc: {x|∀i,x∈A i} ∆ {x|∀i,x∈B i}⊆⋃i,A i ∆ B i:=by
    intro x h;rcases h with ⟨ha,hb⟩|⟨hb,ha⟩
    · change ¬ ∀i,x∈B i at hb;push_neg at hb;obtain ⟨i,ne⟩:=hb;exact mem_iUnion.mpr ⟨i,Or.inl ⟨ha i,ne⟩⟩
    · change ¬ ∀i,x∈A i at ha;push_neg at ha;obtain ⟨i,ne⟩:=ha;exact mem_iUnion.mpr ⟨i,Or.inr ⟨hb i,ne⟩⟩
  exact (FixedDimension.abs_mass_le_cross μ _ _).trans ((measureReal_mono inc).trans
    ((measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun i _=>cf i)).trans_eq (by simp))))

def trialNumerator {Ω:Type*}{p n:ℕ}(h:ℝ)(X:Ω→V p)(x:Fin n→Ω):V p:=fun j=>sumN h (fun y=>X y j) x
def trialThreshold {Ω:Type*}{p n:ℕ}(h t:ℝ)(X:Ω→V p)(x:Fin n→Ω):V p:=fun j=>t*sqrt (h^2*(∑i,(X (x i) j)^2))

theorem raw_hit_reindex {Ω:Type*}{p n:ℕ}(h t:ℝ)(X:Ω→V p)(J:Finset (Fin p))(e:J→Bool):
    signHit (trialNumerator (n:=n) h X) (trialThreshold h t X) J e =
      {x|∀i:Fin (Fintype.card J), x∈rawFaceSet h (signs J e i) t (fun y=>X y (sel J i))}:=by
  rw [signHit_reindex];ext x;apply forall_congr';intro i
  dsimp [rawFaceSet,trialThreshold,trialNumerator,sumN];rw [←Finset.mul_sum];ring_nf

theorem gaussian_hit_reindex {p:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(J:Finset (Fin p))(e:J→Bool)(t:ℝ):
    (factorLaw A).real (signHit id (fun _ _=>t) J e)=
      ((factorLaw A).map (fun x i=>signs J e i*x (sel J i))).real (event (fun _=>true) (fun _=>t)):=by
  have m:MeasurableSet (event (k:=Fintype.card J) (fun _=>true) (fun _=>t)):=by
    change MeasurableSet {x:V (Fintype.card J)|∀i,t<x i}
    simp only [setOf_forall];exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const (measurable_pi_apply i))
  rw [map_measureReal_apply (show Measurable (fun (x:V p)(i:Fin (Fintype.card J))=>signs J e i*x (sel J i)) by fun_prop) m,signHit_reindex];rfl

theorem paired_abs_transfer (x y z w r d:ℝ)(hz:|(x+y)/2-z|≤r)(hw:|(y+x)/2-w|≤r)
    (hu:|d-(x+y)/2|≤0): |d-(z+w)/2|≤r:=by
  have id:d=(x+y)/2:=by linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
  rw [id];exact abs_le.mpr ⟨by linarith only [(abs_le.mp hz).1,(abs_le.mp hw).1],by linarith only [(abs_le.mp hz).2,(abs_le.mp hw).2]⟩

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.gaussian_hit_reindex
