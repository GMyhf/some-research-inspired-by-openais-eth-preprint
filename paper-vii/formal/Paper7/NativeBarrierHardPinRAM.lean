import Paper7.NativeBarrierHardPinAddresses

/-! The unit rule runs on concrete indexed RAM words. Each tested literal
loads its address, compares the output address, and, for an old wire,
reads its previously written bit. A satisfied clause returns immediately. -/
namespace Paper7.NativeHardPins.RAM
open CircuitEncoding SharedCircuit DefinitionalCNF

abbrev Bank:=ℕ→Bool
def old (dst:ℕ) (m:Bank) (i:ℕ):Option Bool:=if i=dst then none else some (m i)
def store (m:Bank) (i:ℕ) (b:Bool):Bank:=fun j=>if j=i then b else m j

structure Visit (V:Type) where
  cells:Option (Clause V)
  ops:ℕ

def test (dst:ℕ) (m:Bank):Clause ℕ→Visit ℕ
  | []=>⟨some [],1⟩
  | l::cs=>if l.1=dst then
      let rest:=test dst m cs;⟨rest.cells.map (l::·),5+rest.ops⟩
    else if m l.1=l.2 then ⟨none,6⟩ else
      let rest:=test dst m cs;⟨rest.cells,6+rest.ops⟩

theorem test_value (c:Clause ℕ) (dst:ℕ) (m:Bank):(test dst m c).cells=reduceClause (old dst m) c:=by
  induction c with
  | nil=>rfl
  | cons l t ih=>
    obtain ⟨i,b⟩:=l;by_cases eq:i=dst
    · simp [test,reduceClause,old,eq,ih]
    · by_cases v:m i=b <;>simp [test,reduceClause,old,eq,v,ih]

theorem test_ops (c:Clause ℕ) (dst:ℕ) (m:Bank):(test dst m c).ops≤6*c.length+1:=by
  induction c with
  | nil=>simp [test]
  | cons l t ih=>
    by_cases a:l.1=dst
    · simp [test,a];omega
    · by_cases b:m l.1=l.2 <;>simp [test,a,b] <;>omega

def sweep (dst:ℕ) (m:Bank):CNF ℕ→CNF ℕ×ℕ
  | []=>([],1)
  | C::F=>
    let q:=test dst m C;let s:=sweep dst m F
    (match q.cells with|none=>s.1|some ys=>ys::s.1,q.ops+4+s.2)
theorem swept (F:CNF ℕ) (dst:ℕ) (m:Bank):(sweep dst m F).1=reduceCNF (old dst m) F:=by
  induction F with
  | nil=>rfl
  | cons c F ih=>simp only [sweep,test_value,ih,reduceCNF,List.filterMap_cons];cases reduceClause (old dst m) c <;>rfl
theorem sweep_ops (F:CNF ℕ) (dst:ℕ) (m:Bank):(sweep dst m F).2≤6*(F.map List.length).sum+5*F.length+1:=by
  induction F with
  | nil=>simp [sweep]
  | cons c F ih=>have one:=test_ops c dst m;simp only [sweep,List.map_cons,List.sum_cons,List.length_cons];omega

def Gate.act (g:Gate) (dst:ℕ) (m:Bank):Bank×ℕ:=
  let records:=g.reduce.rows dst;let z:=sweep dst m records
  (store m dst (found z.1),16+4*records.length+3*(records.map List.length).sum+z.2)
theorem local_result (g:Op (Fin w) k) (m:Bank):
    found ((sweep (w+k) m ((encode g).reduce.rows (w+k))).1)=g.apply (m ∘ address):=by
  rw [normalize,swept]
  have h (v:Op (Fin w) k):reduceCNF (old (w+k) m) ((encode v).rows (w+k))=[[((w+k),v.apply (m∘address))]]:=by
    have past (q:Wire (Fin w) k):old (w+k) m (address q)=some (m (address q)):=if_neg (ne_of_lt (before q))
    have current_:old (w+k) m (w+k)=none:=if_pos rfl
    cases v with
    | constant b=>simp [encode,Gate.rows,reduceCNF,reduceClause,current_,Op.apply]
    | unary f a=>cases ha:m (address a) <;>simp [encode,Gate.rows,reduceCNF,reduceClause,past,current_,Op.apply,ha,Function.comp_apply]
    | binary f a b=>cases ha:m (address a) <;>cases hb:m (address b) <;>simp [encode,Gate.rows,reduceCNF,reduceClause,past,current_,Op.apply,ha,hb,Function.comp_apply]
  rw [h,tidy_value];rfl

theorem record_bounds (g:Gate) (dst:ℕ):(g.rows dst).length≤4 ∧ ((g.rows dst).map List.length).sum≤12:=by cases g <;>simp [Gate.rows]
theorem action_bound (g:Gate) (dst:ℕ) (m:Bank):(g.act dst m).2≤162:=by
  have b:=record_bounds g.reduce dst;have fee:=sweep_ops (g.reduce.rows dst) dst m
  change 16+4*(g.reduce.rows dst).length+3*((g.reduce.rows dst).map List.length).sum+(sweep dst m (g.reduce.rows dst)).2≤162;omega

def execute (dst:ℕ) (m:Bank):List Gate→Bank×ℕ
  | []=>(m,1)
  | g::gs=>let z:=g.act dst m;let r:=execute (dst+1) z.1 gs;(r.1,z.2+3+r.2)
theorem execution_ops (gs:List Gate) (dst:ℕ) (m:Bank):(execute dst m gs).2≤165*gs.length+1:=by
  induction gs generalizing dst m with
  | nil=>simp [execute]
  | cons g gs ih=>have h:=action_bound g dst m;have tail_:=ih (dst+1) (g.act dst m).1;simp only [execute,List.length_cons];omega

theorem execute_append (gs hs:List Gate) (dst:ℕ) (m:Bank):
    (execute dst m (gs++hs)).1=(execute (dst+gs.length) (execute dst m gs).1 hs).1:=by
  induction gs generalizing dst m with
  | nil=>simp [execute]
  | cons g gs ih=>
    simp only [List.cons_append,execute,ih,List.length_cons,show dst+1+gs.length=dst+(gs.length+1) by omega]

theorem bank (p:Program (Op (Fin w)) k) (x:Fin w→Bool) (m:Bank) (input:∀i,m i.val=x i):
    ∀j:Wire (Fin w) k,(execute w m (code p)).1 (address j)=env p x j:=by
  induction p with
  | empty=>intro j;cases j with|inl i=>exact input i|inr j=>exact j.elim0
  | @push k p g ih=>
    let s:=(execute w m (code p)).1;have old_:s∘address=env p x:=funext ih
    intro j;rw [code,execute_append,code_length]
    change store s (w+k) (found (sweep (w+k) s ((encode g).reduce.rows (w+k))).1) (address j)=_
    rw [local_result,old_]
    cases j with
    | inl i=>change (if i.val=w+k then _ else s i.val)=x i;rw [if_neg (by omega)];exact ih (.inl i)
    | inr j=>
      refine Fin.cases ?_ (fun a=>?_) j
      · rw [current,store,if_pos rfl];rfl
      · change store s (w+k) _ (address (lift (.inr a)))=_;rw [same,store,if_neg (ne_of_lt (before _))];exact ih (.inr a)

end Paper7.NativeHardPins.RAM
#print axioms Paper7.NativeHardPins.RAM.bank
#print axioms Paper7.NativeHardPins.RAM.execution_ops

