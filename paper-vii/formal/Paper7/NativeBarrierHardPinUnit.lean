import Paper7.CircuitEncodingCNF

/-! Unit propagation on the original forbidden-tuple gate clauses. A clause
returned as none is already satisfied. A surviving empty list is false. -/
namespace Paper7.NativeHardPins
open CircuitEncoding SharedCircuit DefinitionalCNF

def reduceClause (old:V→Option Bool):Clause V→Option (Clause V)
  | []=>some []
  | (i,b)::t=>match old i with
    | none=>(reduceClause old t).map ((i,b) :: ·)
    | some a=>if a=b then none else reduceClause old t
def reduceCNF (old:V→Option Bool) (F:CNF V):CNF V:=F.filterMap (reduceClause old)

def prior (v:Wire I k→Bool):Wire I (k+1)→Option Bool
  | .inl i=>some (v (.inl i))
  | .inr i=>Fin.cases none (fun j=>some (v (.inr j))) i

theorem prior_parent (v:Wire I k→Bool) (a:Wire I k):prior v (lift a)=some (v a):=by cases a <;>rfl
theorem prior_new (v:Wire I k→Bool):prior v (.inr 0)=none:=rfl

theorem local_unit (g:Op I k) (v:Wire I k→Bool):
    reduceCNF (prior v) (clauses g)=[[((.inr 0),g.apply v)]]:=by
  cases g with
  | constant b=>rfl
  | unary f a=>
    cases h:v a <;>simp [reduceCNF,clauses,reduceClause,prior_parent,prior_new,Op.apply,h]
  | binary f a b=>
    cases ha:v a <;>cases hb:v b <;>simp [reduceCNF,clauses,reduceClause,prior_parent,prior_new,Op.apply,ha,hb]

def found (C:CNF V):Bool:=match C with | [[(_,b)]]=>b | _=>false
def force (g:Op I k) (v:Wire I k→Bool):Bool:=found (reduceCNF (prior v) (clauses g))
theorem forced (g:Op I k) (v:Wire I k→Bool):force g v=g.apply v:=by rw [force,local_unit];rfl

def propagate (x:I→Bool):{k:ℕ}→Program (Op I) k→Fin k→Bool
  | _,.empty=>Fin.elim0
  | _,.push p g=>let z:=propagate x p;Fin.cases (force g (Sum.elim x z)) z

theorem propagated (p:Program (Op I) k) (x:I→Bool):propagate x p=p.run (Op.value x):=by
  induction p with
  | empty=>rfl
  | push p g ih=>rw [propagate,forced,ih];rfl

def accepted (c:Circuit I) (x:I→Bool):Bool:=Sum.elim x (propagate x c.table) c.output
theorem accepted_value (c:Circuit I) (x:I→Bool):accepted c x=c.eval x:=by rw [accepted,propagated];rfl

def removeUnits (assignment:V→Bool) (F:CNF V):CNF V:=reduceCNF (fun i=>some (assignment i)) F
theorem full_clause (c:Clause V) (x:V→Bool):reduceClause (fun i=>some (x i)) c=if clauseValue x c then none else some []:=by
  induction c with
  | nil=>rfl
  | cons l t ih=>
    obtain ⟨i,b⟩:=l;cases h:x i <;>cases b <;>simp [reduceClause,clauseValue,literalValue,h] at ih ⊢ <;>simpa only [h,Bool.not_true,Bool.not_false,Bool.false_or] using ih

theorem output_decides (c:Circuit I) (x:I→Bool):
    reduceClause (fun i=>some (Sum.elim x (propagate x c.table) i)) [(c.output,true)]=if c.eval x then none else some []:=by
  rw [full_clause];change (if Sum.elim x (propagate x c.table) c.output || false then _ else _)=_
  rw [Bool.or_false,show Sum.elim x (propagate x c.table) c.output=c.eval x from accepted_value c x]

end Paper7.NativeHardPins
#print axioms Paper7.NativeHardPins.local_unit
#print axioms Paper7.NativeHardPins.propagated
#print axioms Paper7.NativeHardPins.output_decides

