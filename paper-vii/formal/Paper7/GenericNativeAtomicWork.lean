import Paper7.GenericNativeWork

/-! The decoder-first native DAG has the original additive execution
bill: w genuine decoders followed by the given shared Boolean program.
The cost premise concerns each decoder's actual primitive execution on
the same input value, not the complexity of a terminal semantic answer. -/
namespace Paper7.GenericNative.Work
open SharedCircuit

theorem decoded_cost {S : Signature} {T : Truth S} {w n : ℕ} (price : Price S)
    (D : Decoder S T w) (ids : Fin n → Fin w) (x : Fin w → Bool)
    (B : ℕ) (paid : ∀j,work price (fun _=>D.atom x) (D.code j).body≤B) :
    work price (fun _=>D.atom x) (decode D n ids).body≤n*B := by
  induction n with
  | zero=>exact Nat.zero_le _
  | succ n ih=>
    change work price (fun _=>D.atom x) ((decode D n (fun j=>ids j.succ)).call (D.code (ids 0)) _).body≤_
    rw [called]
    simp only [Port.value]
    simpa [Nat.add_mul] using Nat.add_le_add (ih _) (paid (ids 0))

def atomicProgram {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) := append (decode D w id) (Blocks.flatten (Blocks.translate T p)).body

theorem atomic_cost {S : Signature} {T : Truth S} {w n : ℕ} (price : Price S)
    (D : Decoder S T w) (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool)
    (B : ℕ) (paid : ∀j,work price (fun _=>D.atom x) (D.code j).body≤B) :
    work price (fun _=>D.atom x) (atomicProgram D p).state.body≤w*B+n*limit T price := by
  unfold atomicProgram
  rw [appended,decode_values]
  exact Nat.add_le_add (decoded_cost price D id x B paid) (original T price p x)

theorem atomic_values {S : Signature} {T : Truth S} {w n : ℕ}
    (D : Decoder S T w) (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) (j : Fin n) :
    ((atomicProgram D p).ref ((Blocks.flatten (Blocks.translate T p)).names j)).value
      (fun _=>D.atom x) ((atomicProgram D p).state.body.run (Gate.value (fun _=>D.atom x)))=
      T.bit (p.run (BoolGate.interpret x) j) := by
  rw [Pack.ref_value]
  unfold atomicProgram
  have h:=append_values (decode D w id) (Blocks.flatten (Blocks.translate T p)).body (fun _=>D.atom x)
  rw [h.1,funext h.2,decode_values]
  have e:=(Blocks.flatten_values (Blocks.translate T p) (T.bit ∘ x)).trans (Blocks.values T p x)
  exact congrFun e j

theorem atomic_legal {S : Signature} {T : Truth S} {w n : ℕ}
    (D : Decoder S T w) (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) :
    Legal (fun _=>D.atom x) (atomicProgram D p).state.body := by
  apply append_legal _ _ _ (decode_legal D id x)
  rw [decode_values]
  exact Blocks.flatten_legal _ _ (Blocks.translated_legal T p x)

#print axioms atomic_cost
#print axioms atomic_values
#print axioms atomic_legal
end Paper7.GenericNative.Work
