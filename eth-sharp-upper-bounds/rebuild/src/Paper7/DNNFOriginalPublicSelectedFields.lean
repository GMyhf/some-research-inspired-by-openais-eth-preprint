import Paper7.DNNFOriginalPublicJointAccess

/-! An actual one-hot ordinal from the normalized row selects the
entire original sparse bank across the true original records. A
missing parent returns a zero flag and zero name bits for every slot. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagSource.LocalTables SourceTape.BagScan Origins

def chosenNames (s : Shape (Fin m)) (key : Option ℕ) : List (Fin m):=
  key.elim [] (fun k=>if k<(paths s).length then nameList (originalBag s k) else [])

theorem vacant (u j : ℕ) : StableFilter.packed ([] : List (Fin m)) u j=false:=by
  cases j <;> simp [StableFilter.packed,StableFilter.word]

theorem chosen_pin (s : Shape (Fin m)) (key : Option ℕ) (u j : ℕ) :
    StableFilter.packed (chosenNames s key) u j=key.elim false (fun k=>decide (k<(paths s).length) && StableFilter.packed (nameList (originalBag s k)) u j):=by
  cases key with
  | none=>exact vacant ..
  | some k=>by_cases hk:k<(paths s).length <;> simp [chosenNames,hk,vacant]

def Geometry.stride (g : Geometry d):=bankAt (.constant 0) g.digits g.width (.constant 1)
def Geometry.bankBit (g : Geometry d) (i : Term d) (side : Side) (u j : Term d):=
  choice g.bags (g.desc i side.pin (.constant 0)) (g.originalSlot (.constant 0) u j) g.stride

theorem Geometry.stride_value {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo:Exact g v s F w):
    g.stride.eval v=stepSize (addressWidth m) w:=by
  simp only [Geometry.stride,bank_address,Term.eval,geo.digits,geo.width,after,Nat.one_mul,Nat.zero_add]

theorem Geometry.displaced_slot {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (u j : Term d) (k : ℕ) :
    (g.originalSlot (.constant 0) u j).eval v+k*g.stride.eval v=
      g.localAt.eval v+StableFilter.cell (bankPos s F w k) (addressWidth m) (u.eval v) (j.eval v):=by
  rw [g.slot_value geo,g.stride_value geo]
  simp only [Term.eval,StableFilter.cell,bankPos,after,location,Nat.zero_mul,Nat.add_zero]
  omega

theorem selected_name {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (state : Complete g v s F w old out) (i u j : Term d) (side : Side) (dst : ℕ) (room:g.output.eval v≤dst)
    (ri:i.eval v<Operand.rowCount (postorder s).length w) (slot:u.eval v<w) (digit:j.eval v<addressWidth m+1) :
    let key:=side.ordinal ((generate w (postorder s))[i.eval v]?)
    (g.bankBit i side u j).Yields v out dst (StableFilter.packed (chosenNames s key) (u.eval v) (j.eval v)):=by
  dsimp only
  rw [chosen_pin,←geo.bags]
  apply choice_reads
  · intro k hk
    have d_:=stored_marker g state geo i ri side ⟨k,hk.trans_eq geo.bags⟩
    exact ⟨d_.1.trans_le room,d_.2⟩
  · intro k hk
    rw [g.displaced_slot geo]
    have d_:=stored_name g state geo good ⟨k,hk.trans_eq geo.bags⟩ ⟨u.eval v,slot⟩ ⟨j.eval v,digit⟩
    exact ⟨d_.1.trans_le room,d_.2⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.selected_name
