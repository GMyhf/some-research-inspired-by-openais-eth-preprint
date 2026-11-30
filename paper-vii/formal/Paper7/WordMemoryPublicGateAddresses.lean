import Paper7.WordMemoryBoundedRelation
import Paper7.WordMultiTapeFlatBlock

/-! Every original auxiliary variable has its numerical cell in the
lowered row sequence. The index is the existing CNF variable numbering. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter GateClauses

theorem auxiliary {I O : Type} (c : Block I O) (p : I→Sig) (b : ℕ) (fit:∀i,(p i).cell<b)
    (m : ℤ→Bool) (a : Aux c):
    rows 0 m (lower c p b).body (b+(numbered c a).val:ℕ)=gateValues c (fun i=>sample m (p i)) a:=by
  induction c generalizing b m with
  | wire f=>exact a.elim
  | constant val=>
    cases a
    change writeRow 0 m (constantRow b val) (b+0:ℕ)=val
    rw [Nat.add_zero];exact (last_write _ _).trans (read_constant ..)
  | binary op i j=>
    cases a
    change writeRow 0 m (binaryRow b op (p i) (p j)) (b+0:ℕ)=_
    rw [Nat.add_zero];exact (last_write _ _).trans (read_binary ..)
  | seq l r left_ right_=>
    let L:=lower l p b
    let R:=lower r L.out (b+l.gates)
    have A:=correct l p b fit
    have B:=correct r L.out (b+l.gates) A.outputs
    let m':=rows 0 m L.body
    cases a with
    | inl a=>
      change rows 0 m (L.body++R.body) (b+(numbered l a).val:ℕ)=_
      rw [rows_append]
      exact (unchanged _ _ _ B.above _ (Nat.add_lt_add_left (numbered l a).isLt b)).trans (left_ p b fit m a)
    | inr a=>
      change rows 0 m (L.body++R.body) (b+(l.gates+(numbered r a).val):ℕ)=_
      rw [rows_append,←Nat.add_assoc,right_ L.out _ A.outputs]
      exact congrArg (fun x=>gateValues r x a) (A.value m)
  | fork l r left_ right_=>
    let L:=lower l p b
    let R:=lower r p (b+l.gates)
    have lo:∀i,(p i).cell<b+l.gates:=fun i=>(fit i).trans_le (Nat.le_add_right ..)
    have A:=correct l p b fit
    have B:=correct r p _ lo
    cases a with
    | inl a=>
      change rows 0 m (L.body++R.body) (b+(numbered l a).val:ℕ)=_
      rw [rows_append]
      exact (unchanged _ _ _ B.above _ (Nat.add_lt_add_left (numbered l a).isLt b)).trans (left_ p b fit m a)
    | inr a=>
      change rows 0 m (L.body++R.body) (b+(l.gates+(numbered r a).val):ℕ)=_
      rw [rows_append,←Nat.add_assoc,right_ p (b+l.gates) lo]
      apply congrArg (fun x=>gateValues r x a)
      funext i;exact signed_unchanged m b L.body A.above (p i) (fit i)
  | aig G ins out=>
    exact aig_prefix G (p ∘ ins) b (fun i=>fit (ins i)) m G.decls.size le_rfl a a.isLt

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.auxiliary
