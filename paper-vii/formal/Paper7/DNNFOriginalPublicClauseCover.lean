import Paper7.DNNFOriginalPublicClauseForm

/-! The bounded literal and slot loops decide full clause coverage in
its particular original bag. They preserve the semantics of repeated
variables, either polarity, and the empty variable set. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter BagScan OrdinaryFile.Writer

theorem variables_covered (c : Clause V) [DecidableEq V] (b : Finset V) :
    clauseVars c⊆b ↔ ∀i : Fin c.length,(c.get i).1∈b:=by
  constructor
  · intro inc i;exact inc (by simp only [clauseVars,List.mem_toFinset,List.mem_map];exact ⟨c.get i,List.get_mem ..,rfl⟩)
  · intro all_ u hu
    obtain ⟨e,mem,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨j,eq⟩:=List.mem_iff_get.mp mem
    rw [←eq];exact all_ j

theorem observed_original {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length)
    (i : Fin (F.get r).length) (k : Fin (paths s).length) (raw : List (Fin m))
    (hit : bagAt s ((paths s).get k)=some raw) (fits : raw.toFinset.card≤w) :
    let a:=addressWidth m
    let xs:=(sourceCodec (address m)).bits (s,F)
    let d:=literalBase a s F r.val i.val
    let b:=after xs.length a w k.val
    (List.range w).any (fun j=>observed (prepared s F w) d (location b a j) a)=decide (((F.get r).get i).1∈raw.toFinset):=by
  let a:=addressWidth m
  let xs:=(sourceCodec (address m)).bits (s,F)
  let d:=literalBase a s F r.val i.val
  let b:=after xs.length a w k.val
  let t:=d+a+location b a w
  have limit : location b a w≤t:=Nat.le_add_left .. 
  have slots (j : ℕ) (hj : j<w) : location b a j+1+a≤t:=by
    have le:=Nat.mul_le_mul_right (a+1) hj;rw [Nat.succ_mul] at le
    unfold location at limit ⊢;omega
  exact (member_value (prepared s F w) d b t a w (Nat.le_add_right ..) slots).symm.trans
    (member_original s F w r i k raw hit fits t limit)

theorem cover_original {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length)
    (k : Fin (paths s).length) (raw : List (Fin m)) (hit : bagAt s ((paths s).get k)=some raw)
    (fits : raw.toFinset.card≤w) (start len_ bank aw width : Term d) (v : Fin d→ℕ)
    (st : start.eval v=literalBase (addressWidth m) s F r.val 0) (len : len_.eval v=(F.get r).length)
    (bk : bank.eval v=after ((sourceCodec (address m)).bits (s,F)).length (addressWidth m) w k.val)
    (ax : aw.eval v=addressWidth m) (wi : width.eval v=w) :
    (clauseCover start len_ bank aw width).value v (prepared s F w)=decide (clauseVars (F.get r)⊆raw.toFinset):=by
  apply Bool.eq_iff_iff.mpr
  rw [coverage,decide_eq_true_eq,variables_covered,st,len,bk,ax,wi]
  have emit (j : Fin (F.get r).length) :=observed_original s F w r j k raw hit fits
  simp only [literalBase,Nat.zero_mul,Nat.add_zero] at emit ⊢
  constructor
  · intro all_ i;exact of_decide_eq_true ((emit i).symm.trans (all_ i.val i.isLt))
  · intro all_ j h;exact (emit ⟨j,h⟩).trans (decide_eq_true (all_ ⟨j,h⟩))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.cover_original
