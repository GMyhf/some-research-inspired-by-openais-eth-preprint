import Paper7.DNNFOriginalPublicLocalFields

/-! The owner flag reads only the original fields. The signed clause
test also reads the immutable assignment-digit bitmap. Both fit below
the first per-bag truth accumulator throughout all clause passes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter ClauseScan BagScan OrdinaryFile.Writer

theorem mask_below (base R w j row : ℕ) (key : j < w) (small : row < R+R) :
    MaskTable.address base R j row < base+w*(R+R):=by
  have step_:=Nat.mul_le_mul_right (R+R) key
  rw [Nat.succ_mul] at step_
  unfold MaskTable.address;omega

theorem lookup_safe (x b a w bitmap R row : Term d) (v : Fin d→ℕ) (limit : ℕ)
    (raw : x.eval v+a.eval v ≤ limit)
    (bank_ : ∀j < w.eval v,location (b.eval v) (a.eval v) j+1+a.eval v ≤ limit)
    (digits : ∀j < w.eval v,MaskTable.address (bitmap.eval v) (R.eval v) j (row.eval v) < limit) :
    (readMasked x b a w bitmap R row).safe v limit:=by
  apply (Formula.any_safe ..).2;intro j small
  rw [UniformTableau.bin_safe,UniformTableau.bit_safe,MaskTable.operand_value]
  constructor
  · apply match_safe
    · simpa only [Term.lifted] using raw
    · simpa only [Term.plus,Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,location] using bank_ j small
  · simpa only [Term.lifted,Term.eval,extend,Fin.lastCases_last] using digits j small

theorem literal_safe (x b a w bitmap R row : Term d) (v : Fin d→ℕ) (limit : ℕ)
    (raw : x.eval v+a.eval v < limit)
    (bank_ : ∀j < w.eval v,location (b.eval v) (a.eval v) j+1+a.eval v ≤ limit)
    (digits : ∀j < w.eval v,MaskTable.address (bitmap.eval v) (R.eval v) j (row.eval v) < limit) :
    (literalAt x b a w bitmap R row).safe v limit:=by
  rw [literalAt,UniformTableau.bin_safe,UniformTableau.bit_safe]
  exact ⟨lookup_safe x b a w bitmap R row v limit raw.le bank_ digits,raw⟩

theorem original_clause_safe {s : Shape (Fin m)} {F : CNF (Fin m)} {r : Fin F.length}
    {p : Params d} {v : Fin d→ℕ} (h : Loaded p v s F w r) (k : Fin (paths s).length) (row : Fin (2^w))
    (ix rw_ : Term d) (kv : ix.eval v=k.val) (rv : rw_.eval v=row.val) :
    (p.clause ix rw_).safe v (tableStart s F w):=by
  have low : basis s F w ≤ tableStart s F w:=Nat.le_add_right ..
  apply (Formula.any_safe ..).2;intro i small
  apply literal_safe
  · have yes : i < (F.get r).length:=h.length ▸ small
    have loc : originalRow s F r.val i+addressWidth m < inputLength s F:=(original_bits s F r ⟨i,yes⟩).1
    have end_:=loc.trans_le ((original_stored s (inputLength s F) (addressWidth m) w).trans low)
    simpa only [lit_index,Term.lifted,Term.eval,extend,Fin.lastCases_last,h.start,h.digits,
      originalRow,literalBase,Nat.zero_mul,Nat.add_zero] using end_
  · simp only [Term.lifted,h.width,h.digits,bank_value h,kv]
    intro j hj;exact (inside_bank s (inputLength s F) (addressWidth m) w k ⟨j,hj⟩).trans low
  · simp only [Term.lifted,h.width,bitmap_value h,h.masks,rv]
    intro j hj
    exact mask_below _ _ _ j row.val hj (by have:=row.isLt;omega)

theorem safe_flag {s : Shape (Fin m)} {F : CNF (Fin m)} {r : Fin F.length}
    {p : Params d} {v : Fin d→ℕ} (h : Loaded p v s F w r) (k : Fin (paths s).length)
    (ix : Term d) (kv : ix.eval v=k.val) : (p.first ix).safe v (tableStart s F w):=by
  exact Expr.increase _ (Nat.le_add_right ..)
    (original_owner_safe s F w r k _ _ _ _ _ _ v h.start h.length h.raw h.digits h.width kv)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables.original_clause_safe
