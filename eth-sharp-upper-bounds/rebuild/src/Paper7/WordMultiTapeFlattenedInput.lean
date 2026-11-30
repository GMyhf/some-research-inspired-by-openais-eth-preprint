import Paper7.WordMultiTapeScatteredRead
import Paper7.CircuitLanguageFields
import Paper7.NativeBinaryMemory
import Paper7.WordMultiTapeCounterRawStream

/-! A finite symbol file is supplied as ordinary binary bits. Each
track is gathered from its actual interleaved source address. -/
namespace Paper7.WordSimulation.MultiTape.FlattenedInput
open CounterCode.Stmt.Emitter ScatteredInput NativeBinary ReductionLanguages CircuitLanguages

def encode (put : X→Fin B→Bool) (xs : List X):Input:=
  ⟨xs.length*B,fun i=>let j:Fin xs.length×Fin B:=finProdFinEquiv.symm i;put (xs.get j.1) j.2⟩
def raw (put : X→Fin B→Bool) (xs : List X):=memory (Fields.bits (encode put xs))

theorem encoded (put : X→Fin B→Bool) (xs : List X) (j : Fin xs.length) (h : Fin B) :
    raw put xs (B*j.val+h.val:ℕ)=put (xs.get j) h:=by
  let i:Fin (encode put xs).1:=finProdFinEquiv (j,h)
  have pos : i.val=B*j.val+h.val:=by change h.val+B*j.val=B*j.val+h.val;omega
  have bit:=memory_at (Fields.bits (encode put xs)) ⟨i.val,by simp only [Fields.bits,List.length_ofFn];exact i.isLt⟩
  have bit' : raw put xs i.val=(encode put xs).2 i:=by
    simpa only [Fields.bits,List.get_eq_getElem,List.getElem_ofFn] using bit
  rw [pos] at bit'
  apply bit'.trans
  simp only [i,encode,Equiv.symm_apply_apply]

def fields (source : Fin k) (L : Term d) (i : Fin k) (h : Fin B):Option (ScatteredInput.Field (Term d)):=
  if i=source then some ⟨.constant 0,L,B,h.val⟩ else none

theorem bounded (source : Fin k) (L : Term d) (v : Fin d→ℕ) (N : ℕ)
    (cap : B*L.eval v≤N) : ∀i h f,fields (B:=B) source L i h=some f→(f.values v).valid N:=by
  intro i h f hit
  unfold fields at hit
  split at hit
  · cases hit
    intro j hj
    change j<L.eval v at hj
    change 0+B*j+h.val<N
    have step:=Nat.mul_le_mul_left B (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at step
    have:=h.isLt
    omega
  · cases hit

theorem lane (put : Option X→Fin B→Bool) (blank : put none=fun _=>false)
    (xs : List X) (h : Fin B) (z : ℤ) :
    memory (xs.map (fun x=>put (some x) h)) z=put (CounterCode.Fold.disk xs z) h:=by
  unfold memory Streaming.sym CounterCode.Fold.disk
  by_cases neg:z<0
  · rw [if_pos neg,if_pos neg,blank]
  · rw [if_neg neg,if_neg neg,List.getElem?_map]
    cases xs[z.toNat]? with
    | none=>simp only [Option.map_none,Option.getD_none,blank]
    | some x=>rfl

theorem field (put : Option X→Fin B→Bool) (blank : put none=fun _=>false)
    (xs : List X) (h : Fin B) (z : ℤ) :
    (ScatteredInput.Field.mk 0 xs.length B h.val).read (raw (fun x=>put (some x)) xs) z=
      put (CounterCode.Fold.disk xs z) h:=by
  rw [←lane put blank xs h z]
  apply field_list _ _ _ (by simp) _ z
  intro i
  let j:Fin xs.length:=⟨i.val,by simpa only [List.length_map] using i.isLt⟩
  have h:=encoded (fun x=>put (some x)) xs j h
  simpa only [ScatteredInput.Field.index,Nat.zero_add,List.get_eq_getElem,List.getElem_map] using h

#print axioms field
end Paper7.WordSimulation.MultiTape.FlattenedInput
