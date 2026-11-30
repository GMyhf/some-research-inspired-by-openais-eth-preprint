import Paper7.DNNFOriginalPublicClauseTruth

/-! All original bits needed by a bag's coverage and earliest-owner
predicates lie strictly below the physical assignment-table region.
They therefore remain available throughout the subsequent folds. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter BagScan OrdinaryFile.Writer

theorem neg_safe (f : Formula d) (v : Fin d→ℕ) (t : ℕ) : (negate f).safe v t ↔ f.safe v t:=by
  change (f.safe v t ∧ True) ↔ f.safe v t;simp
theorem every_safe (n : Term d) (f : Formula (d+1)) (v : Fin d→ℕ) (t : ℕ) :
    (every n f).safe v t ↔ ∀i < n.eval v,f.safe (extend v i) t:=by
  simp only [every,neg_safe,Formula.any_safe]

theorem match_safe (x f a : Term d) (v : Fin d→ℕ) (t : ℕ) (xd : x.eval v+a.eval v ≤ t) (fd : f.eval v+1+a.eval v ≤ t) :
    (eqSlot x f a).safe v t:=by
  rw [eqSlot,UniformTableau.bin_safe,UniformTableau.bit_safe,every_safe]
  refine ⟨by omega,?_⟩;intro i hi
  simp only [UniformTableau.bin_safe,UniformTableau.bit_safe,Term.plus,Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last]
  omega

theorem bank_safe (x b a w : Term d) (v : Fin d→ℕ) (t : ℕ) (xd : x.eval v+a.eval v ≤ t)
    (room : ∀j < w.eval v,location (b.eval v) (a.eval v) j+1+a.eval v ≤ t) : (inBank x b a w).safe v t:=by
  apply (Formula.any_safe ..).2;intro j hj
  apply match_safe
  · simpa only [Term.lifted] using xd
  · simpa only [Term.plus,Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,location] using room j hj

theorem cover_safe (start len_ b a w : Term d) (v : Fin d→ℕ) (t : ℕ)
    (raw : ∀i < len_.eval v,start.eval v+i*(a.eval v+2)+a.eval v ≤ t)
    (slots : ∀j < w.eval v,location (b.eval v) (a.eval v) j+1+a.eval v ≤ t) :
    (clauseCover start len_ b a w).safe v t:=by
  apply (every_safe ..).2;intro i hi
  apply bank_safe
  · simpa only [lit_index,Term.lifted,Term.eval,extend,Fin.lastCases_last] using raw i hi
  · simpa only [Term.lifted] using slots

theorem original_qualified_safe {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length)
    (k : Fin (paths s).length) (start len_ L a width ix : Term d) (v : Fin d→ℕ)
    (st : start.eval v=originalRow s F r.val 0) (len : len_.eval v=(F.get r).length) (rawlen : L.eval v=inputLength s F)
    (aw : a.eval v=addressWidth m) (wi : width.eval v=w) (idx : ix.eval v=k.val) :
    (qualified start len_ L a width ix).safe v (basis s F w):=by
  apply cover_safe
  · rw [len,st,aw];intro j hj
    have lit : originalRow s F r.val j+addressWidth m < inputLength s F:=(original_bits s F r ⟨j,hj⟩).1
    have b:=lit.le.trans (original_stored s (inputLength s F) (addressWidth m) w)
    simpa only [originalRow,literalBase,Nat.zero_mul,Nat.add_zero] using b
  · rw [wi,aw,bank_address,rawlen,wi,aw,idx]
    intro j hj;exact inside_bank s (inputLength s F) (addressWidth m) w k ⟨j,hj⟩

theorem original_owner_safe {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length)
    (k : Fin (paths s).length) (start len_ L a width ix : Term d) (v : Fin d→ℕ)
    (st : start.eval v=originalRow s F r.val 0) (len : len_.eval v=(F.get r).length) (rawlen : L.eval v=inputLength s F)
    (aw : a.eval v=addressWidth m) (wi : width.eval v=w) (idx : ix.eval v=k.val) :
    (firstBag start len_ L a width ix).safe v (basis s F w):=by
  rw [firstBag,UniformTableau.bin_safe,every_safe,idx]
  refine ⟨original_qualified_safe s F w r k _ _ _ _ _ _ v st len rawlen aw wi idx,?_⟩
  intro j hj;rw [neg_safe]
  apply original_qualified_safe s F w r ⟨j,hj.trans k.isLt⟩
  · exact (Term.lifted ..).trans st
  · exact (Term.lifted ..).trans len
  · exact (Term.lifted ..).trans rawlen
  · exact (Term.lifted ..).trans aw
  · exact (Term.lifted ..).trans wi
  · simp [Term.eval,extend]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.original_owner_safe
