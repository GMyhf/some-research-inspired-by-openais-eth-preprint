import Paper7.WordMemoryPublicStaticBlock
import Paper7.WordMemoryPublicAuxiliaryOrder

/-! Store all selected outputs of a finite processor block in consecutive
real cells immediately following its original gates. Shared and inverted
output wires are sampled by the appended projection gates. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static
open MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open GateClauses

def pins {O : Type} (n : ℕ) (pick : Fin n → O):Block O (Fin n):=
  Block.vector n (fun i=>.binary (fun a _=>a) (pick i) (pick i))
def store {I O : Type} (c : Block I O) (n : ℕ) (pick : Fin n → O):Block I (Fin n):=
  .seq c (pins n pick)

theorem stored_pin {I O : Type} (c : Block I O) (n : ℕ) (pick : Fin n → O)
    (p : I → Sig) (base : ℕ) (j : Fin n):
    (lower (store c n pick) p base).out j=⟨base+c.gates+j.val,false⟩:=by
  let U:=lower c p base
  let a:Fin n → Block O Unit:=fun i=>.binary (fun x _=>x) (pick i) (pick i)
  change (lower (Block.vector n a) U.out (base+c.gates)).out j=_
  rw [(vector_rows n a U.out (base+c.gates) 1 (fun _=>rfl)).2 j,Nat.one_mul]
  rfl

theorem stored_value {I O : Type} (c : Block I O) (n : ℕ) (pick : Fin n → O)
    (p : I → Sig) (base : ℕ) (fit:∀i,(p i).cell<base) (m : ℤ → Bool) (j : Fin n):
    rows 0 m (lower (store c n pick) p base).body (base+c.gates+j.val:ℕ)=
      c.run (fun i=>sample m (p i)) (pick j):=by
  have h:=congrFun ((correct (store c n pick) p base fit).value m) j
  rw [stored_pin] at h
  simpa [store,pins,Block.run,sample] using h

theorem singleton_bank {α : Type} (n : ℕ) (f : Fin n → α):
    (List.ofFn (fun i=>[f i])).flatten=List.ofFn f:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.ofFn_succ,List.flatten_cons,ih,List.ofFn_succ];rfl

theorem store_aux {I O : Type} (c : Block I O) (n : ℕ) (pick : Fin n → O) (v : I → Bool):
    values (store c n pick) v=values c v++List.ofFn (fun j=>c.run v (pick j)):=by
  change values c v++values (pins n pick) (c.run v)=_
  rw [pins,vector_values];exact congrArg (values c v++·) (singleton_bank n _)

theorem code_value {I O : Type} (c : Block I O) (n : ℕ) (pick : Fin n → O)
    (p : I → Wire k) (base : Term k) (v : Fin k → ℕ) (fit:∀i,(p i).addr.eval v<base.eval v)
    (m : ℤ → Bool) (j : Fin n):
    rows 0 m ((compile (store c n pick) p base).code.rows v) (base.eval v+c.gates+j.val:ℕ)=
      c.run (fun i=>sample m ((p i).at_ v)) (pick j):=by
  rw [(exact_ (store c n pick) p base v).1]
  exact stored_value c n pick _ _ fit m j

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Static.code_value
