import Paper7.DNNFOriginalPublicLocalFold

/-! Read one generated truth cell per original bag using the restriction
of a global assignment in the actual sorted-name order. The conjunction
of these cells is equivalent to the original CNF on that assignment. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
open OrdinarySource DefinitionalCNF WordSimulation WordSimulation.MultiTape BooleanTree Interpreter ClauseScan BagScan

def modelRow (bag : List (Fin m)) (w : ℕ) (z : Fin m→Bool):Fin (2^w):=
  (bitWord (fun j : Fin w=>((nameList bag)[j.val]?).elim false z)).toFin

theorem model_bit (bag : List (Fin m)) (w : ℕ) (z : Fin m→Bool) (j : Fin w) :
    (modelRow bag w z).val.testBit j.val=((nameList bag)[j.val]?).elim false z:=bitWord_digit _ j

theorem original_assignment (bag : List (Fin m)) (w : ℕ) (fit : bag.toFinset.card≤w)
    (z : Fin m→Bool) (x : Fin m) (in_ : x∈bag.toFinset) : valuation (nameList bag) w (modelRow bag w z).val x=z x:=by
  let names:=nameList bag
  have mem : x∈names:=(Coordinates.list_mem (Equiv.refl _) bag.toFinset x).2 in_
  have len : names.length=bag.toFinset.card:=Coordinates.list_length .. 
  apply Bool.eq_iff_iff.mpr
  simp only [valuation,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,eq,yes⟩
    have found:=model_bit bag w z ⟨j,hj⟩
    rw [eq] at found
    exact found.symm.trans yes
  · intro yes
    let j:=names.idxOf x
    have room : j < w:=(List.idxOf_lt_length_iff.mpr mem).trans_le (len ▸ fit)
    have eq : (nameList bag)[j]?=some x:=List.getElem?_idxOf mem
    exact ⟨j,room,eq,(model_bit bag w z ⟨j,room⟩).trans (by rw [eq];exact yes)⟩

theorem clause_agrees (c : Clause (Fin m)) (x y : Fin m→Bool) (match_ : ∀v∈clauseVars c,x v=y v) :
    clauseValue x c=clauseValue y c:=by
  have lit (l : Literal (Fin m)) (hl : l∈c) : literalValue x l=literalValue y l:=by
    have has : l.1∈clauseVars c:=by simp only [clauseVars,List.mem_toFinset,List.mem_map];exact ⟨l,hl,rfl⟩
    simp only [literalValue,match_ _ has]
  apply Bool.eq_iff_iff.mpr
  simp only [clauseValue,List.any_eq_true]
  exact ⟨fun ⟨l,hl,yes⟩=>⟨l,hl,(lit l hl).symm.trans yes⟩,fun ⟨l,hl,yes⟩=>⟨l,hl,(lit l hl).trans yes⟩⟩

theorem required (s : Shape (Fin m)) (k : Fin (paths s).length) (z : Fin m→Bool) (c : Clause (Fin m)) :
    requirement s k z c=true ↔ (vertex s k=s.asTree.locate (clauseVars c) → clauseValue z c=true):=by
  by_cases hit : vertex s k=s.asTree.locate (clauseVars c) <;> simp [requirement,hit]

theorem original_models (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (conn : s.asTree.connected) (primal : s.asTree.primal F) (fits : ∀i,(s.asTree.atBag i).card≤w) (z : Fin m→Bool) :
    (∀k : Fin (paths s).length,∀bag,bagAt s ((paths s).get k)=some bag →
      complete s F w (outAddr s F w k.val (modelRow bag w z).val)=true) ↔ Holds F z:=by
  have result:=local_values s F w conn primal fits
  have germ (c : Clause (Fin m)) (hc : c∈F) (k : Fin (paths s).length) (bag : List (Fin m))
      (at_ : bag.toFinset=s.asTree.atBag (vertex s k)) (owner : vertex s k=s.asTree.locate (clauseVars c)) :
      clauseValue (valuation (nameList bag) w (modelRow bag w z).val) c=clauseValue z c:=by
    have contains:=Tree.locate_contains s.asTree (clauseVars c) conn (primal c hc)
    apply clause_agrees
    intro x hx
    exact original_assignment bag w (at_ ▸ fits _) z x (at_ ▸ owner.symm ▸ contains hx)
  constructor
  · intro tables c hc
    obtain ⟨r,rfl⟩:=List.mem_iff_get.mp hc
    obtain ⟨k,_,owner,_⟩:=original_owner s F r conn primal
    obtain ⟨bag,hit,at_⟩:=real_bag s k
    have yes:=tables k bag hit
    rw [result.2 k (modelRow bag w z) bag hit] at yes
    exact (germ _ hc k bag at_ owner).symm.trans ((required s k _ _).mp (List.all_eq_true.mp yes _ hc) owner)
  · intro model k bag hit
    obtain ⟨actual,found,at_⟩:=real_bag s k
    have eq := Option.some.inj (hit.symm.trans found)
    subst actual
    rw [result.2 k (modelRow bag w z) bag hit,List.all_eq_true]
    intro c hc;apply (required s k _ _).mpr
    intro owner;exact (germ c hc k bag at_ owner).trans (model c hc)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables.original_models
