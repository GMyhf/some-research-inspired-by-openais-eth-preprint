import Paper7.CircuitEncodingCNF
import Paper7.CircuitLanguageExactWidthCNFGate

/-! A uniform four-row Tseitin table for each physically named record.
The unused slots of unary and constant operations point to an existing
primary input. They cannot change the number of extensions. -/
namespace Paper7.PermissionFixedBinaryRows
open SharedCircuit CircuitEncoding DefinitionalCNF
def binary (x:Fin w):Op (Fin w) k→Op (Fin w) k
  | .constant t=>.binary (fun _ _=>t) (.inl x) (.inl x)
  | .unary f a=>.binary (fun t _=>f t) a (.inl x)
  | .binary f a b=>.binary f a b
def table (x:Fin w):{k:ℕ}→Program (Op (Fin w)) k→Program (Op (Fin w)) k
  | _,.empty=>.empty
  | _,.push p o=>.push (table x p) (binary x o)
def circuit (x:Fin w) (c:Circuit (Fin w)):Circuit (Fin w):=⟨c.gates,table x c.table,c.output⟩
theorem eval_ (x:Fin w) (p:Program (Op (Fin w)) k) (a:Fin w→Bool):
    (table x p).run (Op.value a)=p.run (Op.value a):=by
  induction p with
  | empty=>rfl
  | push p op ih=>
    funext j;refine Fin.cases ?_ (fun i=>congrFun ih i) j
    change (binary x op).apply (Sum.elim a ((table x p).run (Op.value a)))=op.apply (Sum.elim a (p.run (Op.value a)))
    rw [ih];cases op <;> rfl
theorem value (x:Fin w) (c:Circuit (Fin w)) (a:Fin w→Bool):(circuit x c).eval a=c.eval a:=by
  change Sum.elim a ((table x c.table).run (Op.value a)) c.output=Sum.elim a (c.table.run (Op.value a)) c.output
  rw [eval_]
theorem block_shape (x:Fin w) (p:Program (Op (Fin w)) k):
    (base (table x p)).map List.length=List.replicate (4*k) 3:=by
  induction p with
  | empty=>rfl
  | @push k p o ih=>
    have f:(clauses (binary x o)).map List.length=[3,3,3,3]:=by cases o <;>rfl
    simp only [table,base,rename,List.map_append,List.map_map,Function.comp_def,List.length_map,f]
    change (base (table x p)).map List.length++[3,3,3,3]=_
    rw [ih,Nat.mul_succ,List.replicate_add];rfl
theorem shape (x:Fin w) (c:Circuit (Fin w)):
    (CircuitEncoding.formula (circuit x c)).map List.length=List.replicate (4*c.gates) 3++[1]:=by
  rw [CircuitEncoding.formula,List.map_append];change (base (table x c.table)).map List.length++[1]=_;rw [block_shape]

#print axioms value
#print axioms shape
end Paper7.PermissionFixedBinaryRows
