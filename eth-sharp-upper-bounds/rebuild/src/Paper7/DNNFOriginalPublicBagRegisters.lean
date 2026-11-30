import Paper7.DNNFOriginalPublicBagTokens

/-! Named register positions for the physical geometry scanner. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

theorem set_pos (pos base a w q x active value : ℕ) (out : List RecordSource.Sym) :
    (small pos base a w q x active out).set 0 value=small value base a w q x active out:=by
  ext j
  · fin_cases j <;> simp [small,vars,Store.set,update]
  · rfl

theorem set_base (pos base a w q x active value : ℕ) (out : List RecordSource.Sym) :
    (small pos base a w q x active out).set 1 value=small pos value a w q x active out:=by
  ext j
  · fin_cases j <;> simp [small,vars,Store.set,update]
  · rfl

theorem set_a (pos base a w q x active value : ℕ) (out : List RecordSource.Sym) :
    (small pos base a w q x active out).set 2 value=small pos base value w q x active out:=by
  ext j
  · fin_cases j <;> simp [small,vars,Store.set,update]
  · rfl

theorem set_w (pos base a w q x active value : ℕ) (out : List RecordSource.Sym) :
    (small pos base a w q x active out).set 3 value=small pos base a value q x active out:=by
  ext j
  · fin_cases j <;> simp [small,vars,Store.set,update]
  · rfl

theorem set_q (pos base a w q x active value : ℕ) (out : List RecordSource.Sym) :
    (small pos base a w q x active out).set 4 value=small pos base a w value x active out:=by
  ext j
  · fin_cases j <;> simp [small,vars,Store.set,update]
  · rfl

theorem set_x (pos base a w q x active value : ℕ) (out : List RecordSource.Sym) :
    (small pos base a w q x active out).set 5 value=small pos base a w q value active out:=by
  ext j
  · fin_cases j <;> simp [small,vars,Store.set,update]
  · rfl

theorem set_active (pos base a w q x active value : ℕ) (out : List RecordSource.Sym) :
    (small pos base a w q x active out).set 6 value=small pos base a w q x value out:=by
  ext j
  · fin_cases j <;> simp [small,vars,Store.set,update]
  · rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
