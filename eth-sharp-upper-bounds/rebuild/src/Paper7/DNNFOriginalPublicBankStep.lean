import Paper7.DNNFOriginalPublicBankCopy

/-! One reusable slot step reads the persistent carry and bank word,
executes the complete sparse sorter cell, and commits both words in place.
Other low addresses, including the original fields, keep their values. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter
open Cell Cell.Hardware

def word (m : ℤ→Bool) (b : ℕ) (p : Port a):=m (spot b p)
def stepRows (slot carry t a : ℕ):=
  Packed.body_ (carry+1) (slot+1) carry slot t a++Flat.Scatter.program (copies slot carry t a)

theorem above (x y c d t a : ℕ) : Flat.Above t (Packed.body_ x y c d t a) := by
  have upper (b : ℕ) (rs : List Row) (h : Flat.Above b rs) (u : t≤b) : Flat.Above t rs:=fun r hr=>u.trans (h r hr)
  intro r hr
  rcases List.mem_append.mp hr with cell|copies_
  · rcases List.mem_append.mp cell with hdr|digit
    · rcases List.mem_append.mp hdr with compare_|flag
      · rcases List.mem_append.mp compare_ with less|greater
        · exact Compare.above x y t a r less
        · exact (Nat.le_add_right t 3).trans (Compare.above y x (t+3) a r greater)
      · exact upper (flagBase t) _ (Flat.Relative.occupied Cell.flags _ _) (Nat.le_add_right _ _) r flag
    · exact upper (startDigits t) _ (payload_high x y (flagAt t 0) (flagAt t 1) (startDigits t) a) (by dsimp [startDigits,flagBase];omega) r digit
  · have all : ∀z∈Packed.moves t a,t≤z.2:=by
      intro z h
      obtain ⟨p,rfl⟩:=Packed.origins _ _ _ h
      change t≤maxAddress t a+Packed.index p
      rw [work_address];omega
    exact Flat.Scatter.scopes _ t all r copies_

theorem inputs_eq (m : ℤ→Bool) (slot carry : ℕ) :
    Cell.inputs (a := a) m (carry+1) (slot+1) carry slot=Sum.elim (word m carry) (word m slot) := by
  funext p
  rcases p with (_|j)|(_|j) <;> simp [Cell.inputs,word,spot,offset,add_comm,add_left_comm]

theorem installed (m : ℤ→Bool) (slot carry t a : ℕ) (sep : slot+a+1≤carry) (end_ : carry+a+1≤t) :
    let R:=rows 0 m (stepRows slot carry t a)
    ∀p : PairPort a,R (target slot carry p)=(splitBlock a).run (Sum.elim (word m carry) (word m slot)) p := by
  let rs:=Packed.body_ (carry+1) (slot+1) carry slot t a
  let M:=rows 0 m rs
  have truth:=Packed.packed_bits m (carry+1) (slot+1) carry slot t a (by omega) (by omega) (by omega) (by omega)
  rw [inputs_eq] at truth
  dsimp only
  intro p
  rw [stepRows,Flat.rows_append]
  exact (commit M slot carry t a sep end_ p).trans (congrFun truth p)

theorem untouched (m : ℤ→Bool) (slot carry t a : ℕ) (i : ℕ) (below : i<t)
    (outside : i<slot ∨ slot+a+1 ≤ i) (away : i<carry ∨ carry+a+1 ≤ i) :
    rows 0 m (stepRows slot carry t a) i=m i := by
  let rs:=Packed.body_ (carry+1) (slot+1) carry slot t a
  let M:=rows 0 m rs
  have low:=Flat.unchanged m t rs (above (carry+1) (slot+1) carry slot t a) i below
  have missed (q : Flat.Scatter.Move) (hit : q∈copies slot carry t a) : i≠q.2:=by
    obtain ⟨p,rfl⟩:=source _ _ _ _ q hit
    rcases p with p|p
    · have h:=fit p;change i≠slot+offset p;omega
    · have h:=fit p;change i≠carry+offset p;omega
  rw [stepRows,Flat.rows_append]
  exact (Flat.Scatter.outside M _ i missed).trans low

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.installed
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.untouched
