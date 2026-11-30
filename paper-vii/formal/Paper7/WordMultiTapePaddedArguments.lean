import Paper7.WordMultiTapeParentCalls

/-! Arguments for a nested call fill its permanent portion and set
every working register to zero by the ordinary setup subroutine. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call

def padded (args : Fin k→Expr l) (h : ℕ) (j : Fin (k+h+1)) : Expr l :=
  if z : j.val<k then args ⟨j.val,z⟩ else .literal 0

theorem padded_start (p : Fin l→ℕ) (args : Fin k→Expr l) (h : ℕ) (out : List Z) :
    loadedStore p (padded args h) out=pack (fun i=>(args i).value p) (emptyStore (h := h) out) := by
  let s:Store Z k:=⟨fun i=>(args i).value p,out⟩
  change loadedStore p (padded args h) out=pack s.reg (emptyStore s.out)
  rw [represented]
  ext i
  · by_cases low : i.val<k <;> simp [loadedStore,padded,Placement.fill,parentBank,MultiTape.Placement.Layout.prefix,low,s,Expr.literal,Expr.value]
  · rfl

theorem padded_size (args : Fin k→Expr l) (h W : ℕ) (required : ∀i,(args i).offset≤W ∧ (args i).terms.length≤W) :
    ∀j,((padded args h) j).offset≤W ∧ ((padded args h) j).terms.length≤W := by
  intro j
  by_cases low : j.val<k
  · simpa [padded,low] using required ⟨j.val,low⟩
  · simp [padded,low,Expr.literal]

theorem pack_limit (p : Fin k→ℕ) (out : List Z) (h B : ℕ) (small : ∀i,p i≤B) :
    ∀j,(pack p (emptyStore (h := h) out)).reg j≤B := by
  let s:Store Z k:=⟨p,out⟩
  change ∀j,(pack s.reg (emptyStore s.out)).reg j≤B
  rw [represented]
  intro j
  change ((parentBank k h).lookup j).elim 0 s.reg≤B
  cases (parentBank k h).lookup j with
  | none=>exact Nat.zero_le _
  | some i=>exact small i

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.padded_start
