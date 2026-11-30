import Paper7.MainUniformCnfSource

/-! All ragged clause rows, including empty conjunctions and empty
clauses, have their ordinary Boolean semantics. Every declared mark
contributes precisely its own false or true external wire. -/
noncomputable section
namespace Paper7.MainUniform.CnfSource.Input
open DefinitionalCNF ClausePrefix MarkedIncidence NativeDfsControl NativeDfsControl.Files
open scoped BigOperators

theorem truthAt (p:Input) (x:Fin p.n→Bool) (f:Fin p.c) (j:Fin p.k):
    p.raw.truth x (f,j)=(p.formula[f.val][j.val]?).elim false (literalValue x):=by
  change ((p.formula[f.val][j.val]?).elim false (fun l=>x l.1==l.2))=_
  cases p.formula[f.val][j.val]? with
  | none=>rfl
  | some l=>rcases l with ⟨v,b⟩;cases b <;>cases h:x v <;>simp [literalValue,h]
theorem acc (p:Input) (x:Fin p.n→Bool) (f:Fin p.c) (j:ℕ) (h:j≤p.k):
    p.raw.accum x f j=((p.formula[f.val]).take j).any (literalValue x):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    have k_:j<p.k:=by omega
    rw [Raw.accum,dif_pos (show j<p.raw.k from k_),p.truthAt,ih k_.le]
    by_cases hi:j<p.formula[f.val].length
    · rw [List.getElem?_eq_getElem hi,List.take_succ_eq_append_getElem hi,List.any_append];simp
    · have low:=Nat.le_of_not_gt hi;rw [List.getElem?_eq_none low,List.take_of_length_le low,List.take_of_length_le (low.trans (Nat.le_succ _))];simp

theorem hold (p:Input) (x:Fin p.n→Bool):p.raw.accepts x↔Holds p.formula x:=by
  have each (f:Fin p.c):p.raw.accum x f p.k=clauseValue x p.formula[f.val]:=by
    rw [p.acc x f p.k le_rfl,List.take_of_length_le (p.width _ (List.getElem_mem ..))];rfl
  constructor
  · intro h c mem;obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp mem;exact (each ⟨i,hi⟩).symm.trans (h ⟨i,hi⟩)
  · intro h f;exact (each f).trans (h _ (List.getElem_mem ..))

def polynomial {T:Type} [CommSemiring T] (p:Input) (w:ℕ→T):T:=
  ∑x:{x:Fin p.n→Bool//Holds p.formula x},∏v,if p.marked v then w (p.wire v (x.val v)).val else 1
theorem rawValue {T:Type} [CommSemiring T] (p:Input) (w:ℕ→T):p.raw.sum w=p.polynomial w:=by
  let e: {x:Fin p.n→Bool//p.raw.accepts x}≃{x:Fin p.n→Bool//Holds p.formula x}:=Equiv.subtypeEquivRight p.hold
  let f:=fun x:{x:Fin p.n→Bool//Holds p.formula x}=>∏v,if p.marked v then w (p.wire v (x.val v)).val else 1
  calc _=∑x,f (e x):=by
         apply Finset.sum_congr rfl;intro x _
         apply Finset.prod_congr rfl;intro v _
         change literalMark (p.pin v (x.val v)) w=if p.marked v then w (p.wire v (x.val v)).val else 1
         cases h:p.marked v <;>simp [literalMark,pin,h]
       _=∑x,f x:=e.sum_comp f
def physical (p:Input):ScheduledLeaf.Formula:=p.raw.physical
theorem physicalFile:Computes file (ScheduledLeaf.Formula.file∘physical):=prepared.then_ (Raw.physicalFile.reindex raw)
theorem costs {T:Type} [CommSemiring T] (p:Input) (w:ℕ→T):
    markedSum p.physical.var p.physical.fac p.physical.sign p.physical.pin w=p.polynomial w:=(p.raw.value w).trans (p.rawValue w)
theorem physicalSize (p:Input):p.physical.V=p.n+13*(p.c*p.k)+3*p.c+4 ∧ p.physical.F≤2*p.physical.V ∧ p.physical.I≤3*p.physical.V:=p.raw.physicalSize
end Paper7.MainUniform.CnfSource.Input
#print axioms Paper7.MainUniform.CnfSource.Input.costs
#print axioms Paper7.MainUniform.CnfSource.Input.physicalFile
