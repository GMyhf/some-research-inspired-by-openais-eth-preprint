import Paper7.WordMemoryPublicAdjacentOrder
import Paper7.WordMemoryPublicExchangeSource
import Paper7.WordMemoryPublicPackingSource

/-! The original first-row and two-row tests share fixed finite kernels.
Each physical instance reads the true in-place sorted word at its full
clock-dependent address and emits every original local gate value. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
open Arithmetic Bitonic GateClauses MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic.PublicAIG.Render (offset)

def field (k : Term p) (i : Fin (PackedLog.width b B 0)):Term p:=
  if i.val ≤ B then .constant i.val else offset k i.val
theorem field_value (k : Term p) (i : Fin (PackedLog.width b B 0)) (v : Fin p → ℕ):
    (field k i).eval v=(bridge b B (k.eval v) i).val:=by
  unfold field bridge;split <;>simp [offset,Term.plus,Term.eval,Bin.eval,Nat.add_comm]

def inputs (b B : ℕ) (k base j : Term p) (z : Pair b B):Static.Wire p:=
  let w:=Packing.widthTerm b B k
  let row:=if z.1 then j else j.minus (.constant 1)
  ⟨(Events.slotTerm base w row).plus (field k z.2),false⟩
def item (i : ℕ) (z : Pair b B):=if z.1 then i else i-1
theorem physical_pin (b B : ℕ) (k base j : Term p) (z : Pair b B) (v : Fin p → ℕ):
    ((inputs b B k base j z).at_ v)=
      ⟨slot (base.eval v) (PackedLog.width b B (k.eval v)) (item (j.eval v) z)+(bridge b B (k.eval v) z.2).val,false⟩:=by
  obtain ⟨side,i⟩:=z;cases side <;>simp [inputs,Static.Wire.at_,Term.plus,Term.minus,Term.eval,Bin.eval,
    field_value,Events.slot_value,Packing.width_value,item]

def evaluated (b B t j : ℕ) (x : ℕ → Code b B t) (z : Pair b B):Bool:=
  bits (.ofFin (x (item j z))) (bridge b B t z.2)
theorem local_source (b B t k i : ℕ) (x : ℕ → Code b B t) (fit:i<slots k):
    localAux (wordPins b B t k) (stimulus k (PackedLog.width b B t) x) i=
      values (if i=0 then first b B else later b B) (evaluated b B t i x):=by
  let r:=wordPins b B t k i
  let p:=wordPins b B t k (i-1)
  let v:=stimulus k (PackedLog.width b B t) x
  have eqR (u : Fin (PackedLog.width b B t)):v (r u)=bits (.ofFin (x i)) u:=by
    change bits (.ofFin (x (i%slots k))) u=_;rw [Nat.mod_eq_of_lt fit]
  have eqP (u : Fin (PackedLog.width b B t)):v (p u)=bits (.ofFin (x (i-1))) u:=by
    change bits (.ofFin (x ((i-1)%slots k))) u=_;rw [Nat.mod_eq_of_lt (by omega)]
  by_cases is0:i=0
  · rw [localAux,previous,if_pos is0,if_pos is0,←first_original,relabel_values]
    apply congrArg (GateClauses.values _);funext z;obtain ⟨side,u⟩:=z;cases side
    · change v (r _) = bits (.ofFin (x (i-1))) _;rw [eqR,is0]
    · exact eqR _
  · rw [localAux,previous,if_neg is0,if_neg is0,←later_original,relabel_values]
    apply congrArg (GateClauses.values _);funext z;obtain ⟨side,u⟩:=z;cases side
    · exact eqP _
    · exact eqR _

def kernelSource {I : Type} (C : Block I Unit) (a : I → Static.Wire p) (t : Term p):Source p:=
  make (Static.compile C a t).code t (.constant C.gates)
theorem kernel_runs {I : Type} (C : Block I Unit) (a : I → Static.Wire p) (t : Term p) (v : Fin p → ℕ)
    (m : ℤ → Bool) (fit:∀i,(a i).addr.eval v<t.eval v):
    let M:=result ((kernelSource C a t).chunks v) m
    M.2=values C (fun j=>sample m ((a j).at_ v)) ∧ ∀z:ℕ,z<t.eval v → M.1 z=m z:=by
  let P:=fun i=>(a i).at_ v
  have h:((Static.compile C a t).code.rows v)=(lower C P (t.eval v)).body:=(Static.exact_ ..).1
  simp only [kernelSource,make,h,result,List.append_nil]
  refine ⟨span_auxiliary C P _ fit m,?_⟩
  exact fun z hz=>unchanged m _ _ (correct C P _ fit).above z hz

def checkSource (b B : ℕ) (k base j tmp : Term p):Source p:=
  let q:=inputs b B k base j
  Packing.selectLE j (.constant 0) (kernelSource (first b B) q tmp) (kernelSource (later b B) q tmp)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent.local_source
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent.kernel_runs
