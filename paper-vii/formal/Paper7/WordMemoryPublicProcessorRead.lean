import Paper7.WordMemoryPublicProcessorLayout

/-! Correctness of one physically addressed history query and of the final
read mask, with the complete old memory outside the accumulator preserved.
The only searched records will be the earlier chronological requests. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter

def requestAt (m : ℤ → Bool) (a : ℕ) (p : SourcePin b B):=m (a+(pinNo p).val:ℕ)
def wordAt (m : ℤ → Bool) (a : ℕ) (i : Fin n):=m (a+i.val:ℕ)

theorem pin_read (a : Term k) (p : SourcePin b B) (v : Fin k → ℕ) (m : ℤ → Bool):
    sample m ((pin a p).at_ v)=requestAt m (a.eval v) p:=by
  simp [pin,direct,Static.Wire.at_,sample,requestAt,Bitonic.PublicAIG.Render.offset,
    Term.plus,Term.eval,Bin.eval]
theorem vec_read (a : Term k) (i : Fin n) (v : Fin k → ℕ) (m : ℤ → Bool):
    sample m ((vector a i).at_ v)=wordAt m (a.eval v) i:=by
  simp [vector,direct,Static.Wire.at_,sample,wordAt,Bitonic.PublicAIG.Render.offset,
    Term.plus,Term.eval,Bin.eval]

theorem read_update (b B : ℕ) (q r a t : Term k) (v : Fin k → ℕ) (m : ℤ → Bool)
    (Q:q.eval v+pinWidth b B ≤ t.eval v) (R:r.eval v+pinWidth b B ≤ t.eval v) (A:a.eval v+B ≤ t.eval v)
    (mem : Memory b B) (before:wordAt m (a.eval v)=bits (mem (addressOf (requestAt (b:=b) (B:=B) m (q.eval v))))):
    let next_:=rows 0 m ((scanCell b B q r a t).rows v)
    wordAt next_ (a.eval v)=bits (afterWrite mem (rawAction (requestAt (b:=b) (B:=B) m (r.eval v)))
        (addressOf (requestAt (b:=b) (B:=B) m (q.eval v)))) ∧
    ∀i:ℕ,i<t.eval v → (i<a.eval v ∨ a.eval v+B ≤ i) → next_ i=m i:=by
  let ports:ScanIn b B → Static.Wire k:=Sum.elim (Sum.elim (pin (b:=b) (B:=B) q) (pin r)) (vector (n:=B) a)
  have fit (x:ScanIn b B):(ports x).addr.eval v<t.eval v:=by
    cases x with
    | inl p=>cases p with
      | inl p=>change q.eval v+(pinNo p).val<t.eval v;have:=(pinNo p).isLt;omega
      | inr p=>change r.eval v+(pinNo p).val<t.eval v;have:=(pinNo p).isLt;omega
    | inr j=>change a.eval v+j.val<t.eval v;have:=j.isLt;omega
  have inputs:(fun x=>sample m ((ports x).at_ v))=
      observe (requestAt (b:=b) (B:=B) m (q.eval v)) (requestAt (b:=b) (B:=B) m (r.eval v)) (bits (mem (addressOf (requestAt (b:=b) (B:=B) m (q.eval v))))) :=by
    funext x;cases x with
    | inl p=>cases p with | inl p=>exact pin_read .. | inr p=>exact pin_read ..
    | inr j=>exact (vec_read a j v m).trans (congrFun before j)
  obtain ⟨next_,old⟩:=Static.changed (updateWord b B) B id ports t a v fit A m
  refine ⟨funext (fun j=>?_),old⟩
  exact (next_ j).trans (by rw [inputs,updated_word];rfl)

theorem read_finish (b B : ℕ) (q a t : Term k) (v : Fin k → ℕ) (m : ℤ → Bool)
    (Q:q.eval v+pinWidth b B ≤ t.eval v) (A:a.eval v+B ≤ t.eval v)
    (mem : Memory b B) (before:wordAt m (a.eval v)=bits (mem (addressOf (requestAt (b:=b) (B:=B) m (q.eval v))))):
    let next_:=rows 0 m ((finishRead b B q a t).rows v)
    wordAt next_ (a.eval v)=bits (response mem (rawAction (requestAt (b:=b) (B:=B) m (q.eval v)))) ∧
    ∀i:ℕ,i<t.eval v → (i<a.eval v ∨ a.eval v+B ≤ i) → next_ i=m i:=by
  let ports:=Sum.elim (pin (b:=b) (B:=B) q) (vector (n:=B) a)
  have fit (x:SourcePin b B ⊕ Fin B):(ports x).addr.eval v<t.eval v:=by
    cases x with
    | inl p=>change q.eval v+(pinNo p).val<t.eval v;have:=(pinNo p).isLt;omega
    | inr j=>change a.eval v+j.val<t.eval v;have:=j.isLt;omega
  have inputs:(fun x=>sample m ((ports x).at_ v))=
      Sum.elim (requestAt (b:=b) (B:=B) m (q.eval v)) (bits (mem (addressOf (requestAt (b:=b) (B:=B) m (q.eval v))))) :=by
    funext x;cases x with
    | inl p=>exact pin_read ..
    | inr j=>exact (vec_read a j v m).trans (congrFun before j)
  obtain ⟨next_,old⟩:=Static.changed (maskReply b B) B id ports t a v fit A m
  refine ⟨funext (fun j=>?_),old⟩
  exact (next_ j).trans (by rw [inputs,masked];rfl)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.read_update
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.read_finish
