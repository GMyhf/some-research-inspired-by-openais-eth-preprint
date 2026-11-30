import Paper7.NativeBinaryAddTemplate

namespace Paper7.NativeBitPredicateFold
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def value (op:Bool→Bool→Bool) (seed:Bool) (f:ℕ→Bool):ℕ→Bool
  | 0=>seed
  | j+1=>op (value op seed f j) (f j)
def body (F:Family (h+1)) (answer:Term (h+1)) (acc:Term h) (op:Bool→Bool→Bool):Family (h+1):=
  .seq F (gateTemplate acc.up answer acc.up op)
def steps (F:Family (h+1)) (answer:Term (h+1)) (acc:Term h) (op:Bool→Bool→Bool)
    (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body F answer acc op).rows (extend v i))
def program (F:Family (h+1)) (answer:Term (h+1)) (acc count:Term h) (op:Bool→Bool→Bool) (seed:Bool):Family h:=
  .seq (gateTemplate (.constant 0) (.constant 0) acc (fun _ _=>seed)) (.each count (body F answer acc op))

theorem iterated (F:Family (h+1)) (answer:Term (h+1)) (acc count:Term h) (op:Bool→Bool→Bool) (seed:Bool)
    (v:Fin h→ℕ) (m ref_:ℤ→Bool) (f:ℕ→Bool)
    (source:∀i:ℕ,i<acc.eval v → m i=ref_ i) (initial:m (acc.eval v)=seed)
    (run_:∀i<count.eval v,∀t:ℤ→Bool,(∀j:ℕ,j<acc.eval v → t j=ref_ j) →
      let out:=rows 0 t (F.rows (extend v i))
      (∀j:ℕ,j<acc.eval v+1 → out j=t j) ∧ out (answer.eval (extend v i))=f i)
    (j:ℕ) (within:j≤count.eval v):
    let out:=rows 0 m (steps F answer acc op v j)
    (∀i:ℕ,i<acc.eval v → out i=m i) ∧ out (acc.eval v)=value op seed f j:=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,initial⟩
  | succ j ih=>
    have previous:=ih (by omega)
    let now:=rows 0 m (steps F answer acc op v j)
    have old:∀i:ℕ,i<acc.eval v → now i=ref_ i:=fun i hi=>(previous.1 i hi).trans (source i hi)
    have hit:=run_ j (by omega) now old
    let mid:=rows 0 now (F.rows (extend v j))
    have kept:mid (acc.eval v)=now (acc.eval v):=hit.1 _ (by omega)
    have prev:now (acc.eval v)=value op seed f j:=previous.2
    have bit:mid (answer.eval (extend v j))=f j:=hit.2
    have split:steps F answer acc op v (j+1)=steps F answer acc op v j++(body F answer acc op).rows (extend v j):=by
      simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split,rows_append]
    simp only [body,Family.rows,rows_append,gateTemplate,Term.lifted,rows]
    constructor
    · intro i hi
      change writeRow 0 mid (gate (acc.eval v) (answer.eval (extend v j)) (acc.eval v) op) i=m i
      rw [gate_value,if_neg (by omega:(i:ℤ)≠acc.eval v)]
      exact (hit.1 i (by omega)).trans (previous.1 i hi)
    · change writeRow 0 mid (gate (acc.eval v) (answer.eval (extend v j)) (acc.eval v) op) (acc.eval v)=_
      rw [gate_value,if_pos rfl,kept,prev,bit]
      rfl

theorem computed (F:Family (h+1)) (answer:Term (h+1)) (acc count:Term h) (op:Bool→Bool→Bool) (seed:Bool)
    (v:Fin h→ℕ) (m:ℤ→Bool) (f:ℕ→Bool)
    (run_:∀i<count.eval v,∀t:ℤ→Bool,(∀j:ℕ,j<acc.eval v → t j=m j) →
      let out:=rows 0 t (F.rows (extend v i))
      (∀j:ℕ,j<acc.eval v+1 → out j=t j) ∧ out (answer.eval (extend v i))=f i):
    let out:=rows 0 m ((program F answer acc count op seed).rows v)
    (∀i:ℕ,i<acc.eval v → out i=m i) ∧ out (acc.eval v)=value op seed f (count.eval v):=by
  let start:=writeRow 0 m (gate 0 0 (acc.eval v) (fun _ _=>seed))
  have old:∀i:ℕ,i<acc.eval v → start i=m i:=by
    intro i hi
    simp only [start,gate_value,if_neg (by omega:(i:ℤ)≠acc.eval v)]
  have initial:start (acc.eval v)=seed:=by simp only [start,gate_value,if_true]
  have result:=iterated F answer acc count op seed v start m f old initial run_ (count.eval v) le_rfl
  simp only [program,Family.rows,gateTemplate,Term.eval,rows_append,rows]
  exact ⟨fun i hi=>(result.1 i hi).trans (old i hi),result.2⟩

theorem all_value (P:ℕ→Prop) [DecidablePred P] (j:ℕ):
    value (· && ·) true (fun i=>decide (P i)) j=decide (∀i<j,P i):=by
  induction j with
  | zero=>simp [value]
  | succ j ih=>
    rw [value,ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨before,last⟩ i hi
      by_cases eq_:i=j
      · exact eq_ ▸ last
      · exact before i (by omega)
    · intro all_
      exact ⟨fun i hi=>all_ i (by omega),all_ j (by omega)⟩

theorem none_value (P:ℕ→Prop) [DecidablePred P] (j:ℕ):
    value (fun a b=>a && !b) true (fun i=>decide (P i)) j=decide (∀i<j,¬P i):=by
  have same:value (fun a b=>a && !b) true (fun i=>decide (P i)) j=
      value (· && ·) true (fun i=>decide (¬P i)) j:=by
    induction j with
    | zero=>rfl
    | succ j ih=>simp only [value,ih,decide_not]
  exact same.trans (all_value (fun i=>¬P i) j)

theorem any_value (P:ℕ→Prop) [DecidablePred P] (j:ℕ):
    value (· || ·) false (fun i=>decide (P i)) j=decide (∃i<j,P i):=by
  induction j with
  | zero=>simp [value]
  | succ j ih=>
    rw [value,ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi,yes⟩|last)
      · exact ⟨i,by omega,yes⟩
      · exact ⟨j,by omega,last⟩
    · rintro ⟨i,hi,yes⟩
      by_cases eq_:i=j
      · exact Or.inr (eq_ ▸ yes)
      · exact Or.inl ⟨i,by omega,yes⟩

end Paper7.NativeBitPredicateFold
#print axioms Paper7.NativeBitPredicateFold.computed
#print axioms Paper7.NativeBitPredicateFold.any_value
