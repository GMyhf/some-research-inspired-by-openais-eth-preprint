import Paper7.WordMemoryCachedAIGPass

/-! Reconstruct the exact cached AIG of the original variable-width
comparison from public arithmetic input indices, including all atoms
and the unused false declaration. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat Std.Tactic.BVDecide

def atomGraph (n : ℕ) : Graph (Fin n):=
  ⟨(.false::(List.ofFn (id:Fin n→Fin n)).reverse.map AIG.Decl.atom).toArray,fun _=>none⟩
def leftPin (w i : ℕ):Pin:=(2*w-i,false)
def rightPin (w i : ℕ):Pin:=(w-i,false)
def rebuilt (w : ℕ):Graph (Fin (w+w))×Pin:=
  negResult (walk (leftPin w) (negate ∘ rightPin w) 0 w (atomGraph (w+w),(0,true)))
def original (w : ℕ):=BVPred.mkUlt (declareAtoms (w+w) id).graph (RingOp.twoWords w)

theorem source_atoms (n : ℕ):graph (declareAtoms n (id:Fin n→Fin n)).graph=atomGraph n:=by
  obtain ⟨ds,_,cache⟩:=atoms n (id:Fin n→Fin n)
  apply (Graph.mk.injEq ..).mpr;constructor
  · exact (Array.toList_inj).mp (by simpa [atomGraph] using ds)
  · exact funext cache

theorem reconstructed (w : ℕ):output (original w)=rebuilt w:=by
  let A:=declareAtoms (w+w) (id:Fin (w+w)→Fin (w+w))
  let V:=RingOp.twoWords w
  obtain ⟨_,entries,_⟩:=atoms (w+w) (id:Fin (w+w)→Fin (w+w))
  have left_ (j : ℕ) (h:j<w):pin (V.lhs.get j h)=leftPin w j:=by
    simp only [V,RingOp.twoWords,refVector_get,entries,leftPin];change (w+w-j,false)=(2*w-j,false);congr 1;omega
  have right_ (j : ℕ) (h:j<w):pin (V.rhs.get j h)=rightPin w j:=by
    simp only [V,RingOp.twoWords,refVector_get,entries,rightPin];change (w+w-(w+j),false)=(w-j,false);congr 1;omega
  have real:=ult A.graph V.lhs V.rhs (leftPin w) (rightPin w) left_ right_
  change output (original w)=negResult (walk _ _ _ _ (graph A.graph,_)) at real
  rw [show graph A.graph=atomGraph (w+w) from source_atoms _] at real
  exact real

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.reconstructed
