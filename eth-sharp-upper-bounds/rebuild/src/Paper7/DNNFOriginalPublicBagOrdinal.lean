import Paper7.DNNFOriginalPublicRawBagFile
import Paper7.DNNFOriginalFirstOwner

/-! The physical index of a bag is its particular left-first leaf
ordinal. This fixes the bank to read when assigning a clause owner. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape Interpreter BagScan OrdinaryFile.Writer

def pathAt [DecidableEq V] : (s : Shape V)→s.asTree.Vertex→List Bool
  | .bag _,_=>[] | .attach l _,.inl i=>false::pathAt l i | .attach _ r,.inr j=>true::pathAt r j

theorem physical_order [DecidableEq V] (s : Shape V) : (Tree.ordered s.asTree).map (pathAt s)=paths s:=by
  induction s with
  | bag=>rfl
  | attach l r hl hr=>
    change (((Tree.ordered l.asTree).map Sum.inl++(Tree.ordered r.asTree).map Sum.inr).map (pathAt (.attach l r)))=_
    simp only [List.map_append,List.map_map,paths,←hl,←hr]
    rfl

theorem path_bag [DecidableEq V] (s : Shape V) (i : s.asTree.Vertex) :
    ∃b,bagAt s (pathAt s i)=some b ∧ b.toFinset=s.asTree.atBag i:=by
  induction s with
  | bag b=>exact ⟨b,rfl,rfl⟩
  | attach l r hl hr=>cases i with | inl i=>exact hl i | inr i=>exact hr i

theorem at_ordinal {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (k : Fin (paths s).length)
    (b : List (Fin m)) (hit : bagAt s ((paths s).get k)=some b) :
    let a:=addressWidth m
    let src:=(sourceCodec (address m)).bits (s,F)
    let es:=entries a 0 (erased s)
    ∀j : Fin w,∀p : Port a,rows 0 (input src) (allRows src.length a w es)
       (spot (location (after src.length a w k.val) a j.val) p)=
       bankPins (Equiv.refl (Fin m)) (Coordinates.listing (Equiv.refl _) b.toFinset).values (j,p) :=by
  let a:=addressWidth m
  let src:=(sourceCodec (address m)).bits (s,F)
  let es:=entries a 0 (erased s)
  let path:=(paths s).get k
  let e:=Entry.mk (start a s path) b.length
  have directory : es=(paths s).map (fun p=>⟨start a s p,lengthAt s p⟩):=by dsimp only [es];rw [erased_entries,entries_eq];simp only [Nat.zero_add]
  have index_ : k.val<es.length:=by simpa only [directory,List.length_map] using k.isLt
  have entry : es[k.val]=e:=by
    rw [List.getElem_of_eq directory]
    simp only [List.getElem_map,e,path,lengthAt,←List.get_eq_getElem,hit,Option.getD_some]
  let lhs:=es.take k.val
  let rhs:=es.drop (k.val+1)
  have pieces : es=lhs++e::rhs:=by simp only [lhs,rhs,←entry,List.getElem_cons_drop,List.take_append_drop]
  obtain ⟨fields,bits⟩:=original s F path b hit
  obtain ⟨positive,mark⟩:=first_token s F
  have before (v : Entry) (live : v∈lhs) : location v.first a v.count≤src.length:=by
    have member : v∈es:=by rw [pieces];exact List.mem_append_left _ live
    obtain ⟨p,b,_,eq,data⟩:=located_entries s F v member
    rw [eq] at data ⊢;exact data.1
  have obs:=observe (input src) src.length a w lhs rhs e before fields positive mark (past src)
  change raw (input src) e.first a e.count=rawPins (Equiv.refl (Fin m)) b.get at bits
  rw [bits,sparse_coordinates] at obs
  have len : lhs.length=k.val:=List.length_take_of_le index_.le
  rw [len,←pieces] at obs
  exact obs

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.at_ordinal
