import MarkedRankBounds
namespace SelfNormalized.MarkedInnerRanks
open Real Finset Experiments EmpiricalCalibration MarkedRoot MarkedNoise MarkedScoreBands MarkedCountBands MarkedRankBounds
open scoped Classical
noncomputable section
variable {n:ℕ}[NeZero n]
theorem upper_transfer (g:Fin n→ℝ)(S:Finset (Fin n))(J:Finset ℕ){A t c:ℝ}(ap:0<A)(tp:0<t)
 (price:t≤(0.001*A)^2)(shift:sqrt n*((S.card:ℝ)/n)≤0.001)
 (E:Rows n 1→Prop)(force:∀(y:Rows n 1)(l:ℕ),l∈J→bounds S.card l (root y)→¬E y):
 empirical (sample g S A c) {y|E y}≤1-(∑j∈J,mass n S.card j)+2*energy g/t:=by
 let X:=sample g S A c
 have h:=transfer (c:=c) g S J ap tp price shift (fun y=>¬E y) force
 have eq:=MarkedTableMass.complement (fun r:Occupancy.Draw n=>E (selected X r))
 change empirical X {y|E y}+empirical X {y|¬E y}=1 at eq
 dsimp [X] at eq;linarith

theorem inner (g:Fin n→ℝ)(S:Finset (Fin n)){A t c:ℝ}(ap:0<A)(tp:0<t)
 (price:t≤(0.001*A)^2)(shift:sqrt n*((S.card:ℝ)/n)≤0.001)(eg:2*energy g/t≤0.005)
 (h:S.card=1 ∨ S.card=2)(parent:bounds 1 S.card (root (sample g S A c)))
 (m2:(0.18:ℝ)<mass n 1 2)
 (m45:(0.12:ℝ)<∑j∈({4,5}:Finset ℕ),mass n 2 j)
 (m02:(0.55:ℝ)<∑j∈({0,2}:Finset ℕ),mass n 1 j)
 (m0145:(0.53:ℝ)<∑j∈({0,1,4,5}:Finset ℕ),mass n 2 j):
 let X:=sample g S A c
 leftRank .upper X≤0.9 ∧ empiricalRank X≤0.50:=by
 intro X
 rcases h with s|s
 · rw [s] at parent
   have vx:=parent.2.2.1 ⟨rfl,rfl⟩
   change |root X| < 0.1 at vx
   obtain ⟨v1,v2⟩:=abs_lt.mp vx
   constructor
   · have u:=upper_transfer (c:=c) g S {2} ap tp price shift (fun y=>maximum .upper y<maximum .upper X) (by
       intro y l jl b
       rw [s] at b;simp only [max_eq]
       change ¬(root y<root X)
       simp only [mem_insert,mem_singleton] at jl
       rcases jl with rfl
       linarith [(b.2.2.2.1 ⟨rfl,rfl⟩).1,le_abs_self (root y),neg_le_abs (root y)]
       )
     rw [s] at u;simp only [sum_singleton] at u;change empirical (sample g S A c) _≤_;dsimp only [X] at *;linarith
   · have u:=upper_transfer (c:=c) g S {0,2} ap tp price shift (fun y=>maximum .absolute y≤maximum .absolute X) (by
       intro y l jl b
       rw [s] at b;simp only [max_eq]
       change ¬(|root y| ≤ |root X|)
       simp only [mem_insert,mem_singleton] at jl
       rcases jl with rfl|rfl
       · linarith [b.2.1 ⟨rfl,rfl⟩,le_abs_self (root y),neg_le_abs (root y)]
       · linarith [(b.2.2.2.1 ⟨rfl,rfl⟩).1,le_abs_self (root y),neg_le_abs (root y)]
       )
     rw [s] at u;change empirical (sample g S A c) _≤_;dsimp only [X] at *;linarith
 · rw [s] at parent
   obtain ⟨v1,v2⟩:=parent.2.2.2.1 ⟨rfl,rfl⟩
   change 0.2<root X at v1;change root X<0.8 at v2
   have vx:|root X| < 0.8:=abs_lt.mpr ⟨by linarith,v2⟩
   constructor
   · have u:=upper_transfer (c:=c) g S {4,5} ap tp price shift (fun y=>maximum .upper y<maximum .upper X) (by
       intro y l jl b
       rw [s] at b;simp only [max_eq]
       change ¬(root y<root X)
       simp only [mem_insert,mem_singleton] at jl
       rcases jl with rfl|rfl
       · linarith [b.2.2.2.2.2.2 ⟨rfl,Or.inl rfl⟩,le_abs_self (root y),neg_le_abs (root y)]
       · linarith [b.2.2.2.2.2.2 ⟨rfl,Or.inr rfl⟩,le_abs_self (root y),neg_le_abs (root y)]
       )
     rw [s] at u;change empirical (sample g S A c) _≤_;dsimp only [X] at *;linarith
   · have u:=upper_transfer (c:=c) g S {0,1,4,5} ap tp price shift (fun y=>maximum .absolute y≤maximum .absolute X) (by
       intro y l jl b
       rw [s] at b;simp only [max_eq]
       change ¬(|root y| ≤ |root X|)
       simp only [mem_insert,mem_singleton] at jl
       rcases jl with rfl|rfl|rfl|rfl
       · linarith [b.2.2.2.2.1 ⟨rfl,rfl⟩,le_abs_self (root y),neg_le_abs (root y)]
       · linarith [b.2.2.2.2.2.1 ⟨rfl,rfl⟩,le_abs_self (root y),neg_le_abs (root y)]
       · linarith [b.2.2.2.2.2.2 ⟨rfl,Or.inl rfl⟩,le_abs_self (root y),neg_le_abs (root y)]
       · linarith [b.2.2.2.2.2.2 ⟨rfl,Or.inr rfl⟩,le_abs_self (root y),neg_le_abs (root y)]
       )
     rw [s] at u;change empirical (sample g S A c) _≤_;dsimp only [X] at *;linarith
end
end SelfNormalized.MarkedInnerRanks
#print axioms SelfNormalized.MarkedInnerRanks.inner
