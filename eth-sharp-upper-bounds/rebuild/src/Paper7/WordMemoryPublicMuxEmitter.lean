import Paper7.WordMemoryCachedAIGColumnRows
import Paper7.WordMemoryPublicGateVector

/-! A dynamic-width multiplexer bank emits every intermediate AND,
negated-control AND, and OR in the original vector address order. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG.Render
open MultiTape MultiTape.Flat MultiTape.Interpreter
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def lutGate (dst a b : Term k) (f : Bool→Bool→Bool) (u v : Bool):Family k:=
  .gate a b dst (mask (fun x y=>f (xor x u) (xor y v)))

def muxCell (dst c t e : Term k) (tn en : Bool):Family k:=
  .seq (lutGate dst c t (· && ·) false tn) <|
  .seq (lutGate (offset dst 1) c e (fun a y=> !a && y) false en)
    (lutGate (offset dst 2) dst (offset dst 1) (· || ·) false false)

theorem mux_cell (d c t e : Term k) (tn en : Bool) (v : Fin k→ℕ):
    (muxCell d c t e tn en).rows v=muxList (d.eval v) ⟨c.eval v,false⟩ ⟨t.eval v,tn⟩ ⟨e.eval v,en⟩:=rfl

def muxes (w dst c t e : Term k) (tn en : Bool):Family k:=
  .each w (muxCell (dst.up.plus ((.constant 3:Term (k+1)).times index)) c.up (t.up.plus index) (e.up.plus index) tn en)

theorem mux_bank (w dst c t e : Term k) (tn en : Bool) (v : Fin k→ℕ):
    (muxes w dst c t e tn en).rows v=
      (List.ofFn (fun i:Fin (w.eval v)=>muxList (dst.eval v+3*i.val) ⟨c.eval v,false⟩
        ⟨t.eval v+i.val,tn⟩ ⟨e.eval v+i.val,en⟩)).flatten:=by
  rw [muxes,Family.rows]
  simp only [mux_cell,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,index_value]
  rw [List.flatMap_def]
  congr 1;apply List.ext_getElem
  · simp
  · intro i h h';simp

end Paper7.WordSimulation.Bitonic.PublicAIG.Render
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.Render.mux_bank
