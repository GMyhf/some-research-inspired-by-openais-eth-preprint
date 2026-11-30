import Paper7.WordMemoryPublicStaticBlock

/-! Executing distinct consecutive gate destinations over stable source
cells. The proof accounts for every real instruction in the sequence and
also gives preservation of the whole prefix and exterior. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
open MultiTape MultiTape.Flat MultiTape.Interpreter

theorem prefix_columns (r : Fin n → Interpreter.Row) (m : ℤ → Bool) (b : ℕ) (f : Fin n → Bool)
    (dst:∀i,(r i).dst=b+i.val)
    (value:∀i (q:ℤ → Bool),(∀a:ℕ,a<b → q a=m a) → Flat.readRow (r i) q=f i)
    (t : ℕ) (fit:t ≤ n):
    let z:=rows 0 m (prefixRows r t fit)
    (∀i:Fin n,i.val<t → z (b+i.val:ℕ)=f i) ∧
      ∀a:ℕ,(a<b ∨ b+t ≤ a) → z a=m a:=by
  induction t with
  | zero=>exact ⟨fun _ h=>by omega,fun _ _=>rfl⟩
  | succ t ih=>
    let j:Fin n:=⟨t,by omega⟩
    let prev:=rows 0 m (prefixRows r t (by omega))
    obtain ⟨old,outside⟩:=ih (by omega)
    have last:(r j).dst=b+t:=dst j
    rw [prefixRows,rows_append]
    constructor
    · intro i hi
      by_cases eq:i.val=t
      · have same:i=j:=Fin.ext eq;subst i
        change writeRow 0 prev (r j) (b+t:ℕ)=f j
        rw [←last,last_write];exact value j prev (fun a ha=>outside a (Or.inl ha))
      · exact (other_write prev (r j) (b+i.val) (by omega)).trans (old i (by omega))
    · intro a miss
      exact (other_write prev (r j) a (by omega)).trans (outside a (by omega))

theorem columns (r : Fin n → Interpreter.Row) (m : ℤ → Bool) (b : ℕ) (f : Fin n → Bool)
    (dst:∀i,(r i).dst=b+i.val)
    (value:∀i (q:ℤ → Bool),(∀a:ℕ,a<b → q a=m a) → Flat.readRow (r i) q=f i):
    let z:=rows 0 m (List.ofFn r)
    (∀i:Fin n,z (b+i.val:ℕ)=f i) ∧ ∀a:ℕ,(a<b ∨ b+n ≤ a) → z a=m a:=by
  have bound:=prefix_columns r m b f dst value n le_rfl
  rw [Static.numeric_prefix,List.take_of_length_le (by simp)] at bound
  exact ⟨fun i=>bound.1 i i.isLt,bound.2⟩

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.columns
