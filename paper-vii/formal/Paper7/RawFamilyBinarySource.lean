import Paper7.RawFamilyExecution
import Paper7.WordMultiTapeReplayConfig

/-! Exact reconstruction of the entire bare family machine initial
configuration from the interleaved ordinary binary source file. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open RecordSource.Physical.Producer

def sourceTape (F : Family k):=(front (registerCount F+1)).slot (Fold.Replay.focus (registerCount F))
def control (F : Family k) (hk : k≤252):=(boot F hk []).register
def binarySource (hk : k≤252) (v : Fin k→ℕ) (xs : List Bool):=
  FlattenedInput.encode (fun x=>(alphabet hk).put (some x)) (file v xs)

theorem alphabet_blank (hk : k≤252):(alphabet hk).put none=fun _=>false:=by
  funext i
  change (BitVec.ofFin (0:Fin 256):BitVec 8).getLsbD i.val=false
  simp

theorem raw_boot (F : Family k) (hk : k≤252) (xs : List (Token k)):
    boot F hk xs=FlattenedInput.config (control F hk) (sourceTape F) (alphabet hk).put xs:=by
  let r:=registerCount F
  let C:=Fold.Replay.start (bits (firstScan F)) (bits (secondScan F)) r (alphabet hk) xs
  have initial_:=Fold.Replay.raw_config (bits (firstScan F)) (bits (secondScan F)) r (alphabet hk) xs
  change C=FlattenedInput.config _ (Fold.Replay.focus r) _ xs at initial_
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    change ((front (r+1)).lookup i).elim 0 C.head=0
    rw [initial_]
    cases (front (r+1)).lookup i <;>rfl
  · funext i z h
    simp only [MultiTape.Placement.fill,allTracks,MultiTape.Placement.Layout.refl,background,ite_self]
    cases at_:(front (r+1)).lookup i with
    | none=>
      have ne:i≠sourceTape F:=by
        intro eq;subst i
        change (front (r+1)).lookup ((front (r+1)).slot (Fold.Replay.focus r))=none at at_
        rw [(front (r+1)).lookup_slot] at at_
        cases at_
      change false=(if i=sourceTape F then _ else false)
      rw [if_neg ne]
    | some j=>
      have position:(front (r+1)).slot j=i:=(front (r+1)).slot_lookup i j at_
      have same:i=sourceTape F↔j=Fold.Replay.focus r:=by
        rw [←position]
        exact (front (r+1)).injective.eq_iff
      change C.tape j z h=(if i=sourceTape F then _ else false)
      rw [initial_]
      change (if j=Fold.Replay.focus r then _ else false)=(if i=sourceTape F then _ else false)
      simp only [same]

theorem binary_clock (F : Family k) (hk : k≤252):∃C e : ℕ,
    ∀(v : Fin k→ℕ) (xs : List Bool),∃t,t≤C*((binarySource hk v xs).1+1)^e ∧
      let R:=run (machine F hk) (boot F hk (file v xs)) t
      (∀z,R.tape (memory F) z 0=Interpreter.rows 0
        (DNNF.OrdinaryTree.SparseOrder.SourceTape.input xs) (F.rows v) z) ∧
      (machine F hk).table[MultiTape.code (MultiTape.read R)]=none:=by
  obtain ⟨C,e,works⟩:=physical F hk
  refine ⟨C,e,?_⟩;intro v xs
  obtain ⟨t,ht,mem,stop⟩:=works v xs
  have size:(file v xs).length+1≤(binarySource hk v xs).1+1:=by
    change (file v xs).length+1≤(file v xs).length*8+1
    omega
  exact ⟨t,ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left size e)),mem,stop⟩

#print axioms raw_boot
#print axioms binary_clock
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
