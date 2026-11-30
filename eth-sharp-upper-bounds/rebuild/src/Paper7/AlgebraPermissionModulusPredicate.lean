import Paper7.AlgebraPermissionModulusFold

/-! Bounded predicates over immutable input cells compile to a
fixed finite row template. All connective and loop outputs occupy
actual addresses, and every dynamic tape read has a proved bound. -/
namespace Paper7.PermissionModulusPredicate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation CircuitLanguages.Preparation.ResidueVerdict PermissionModulusFold
inductive Test:ℕ→Type where
  | word (a:Term k): Test k
  | fixed (b:Bool): Test k
  | branch (a b:Term k) (yes no:Test k): Test k
  | binary (op:Bool→Bool→Bool) (a b:Test k): Test k
  | sweep (n:Term k) (op:Bool→Bool→Bool) (init:Bool) (body:Test (k+1)):Test k

def Test.value:{k:ℕ}→Test k→(Fin k→ℕ)→(ℤ→Bool)→Bool
  | _,.word a,v,m=>m (a.eval v)
  | _,.fixed b,_,_=>b
  | _,.branch a b yes no,v,m=>if a.eval v=b.eval v then yes.value v m else no.value v m
  | _,.binary op a b,v,m=>op (a.value v m) (b.value v m)
  | _,.sweep n op init body,v,m=>fold op init (fun j=>body.value (extend v j) m) (n.eval v)
def Test.safe:{k:ℕ}→Test k→(Fin k→ℕ)→ℕ→Prop
  | _,.word a,v,N=>a.eval v<N
  | _,.fixed _,_,_=>True
  | _,.branch a b yes no,v,N=>if a.eval v=b.eval v then yes.safe v N else no.safe v N
  | _,.binary _ a b,v,N=>a.safe v N ∧ b.safe v N
  | _,.sweep n _ _ body,v,N=>∀j,j<n.eval v → body.safe (extend v j) N
def Test.program:{k:ℕ}→Test k→Term k→Family k
  | _,.word a,b=>gateTemplate a a b (fun x _=>x)
  | _,.fixed c,b=>put b c
  | _,.branch x y a c,b=>.branch x y (a.program b) (c.program b)
  | _,.binary op a c,b=>pair b op (a.program b) (c.program (next b))
  | _,.sweep n op init body,b=>loop n b op init (body.program (next b.up))
theorem Test.exec (p:Test k) (b:Term k) (v:Fin k→ℕ) (raw:ℤ→Bool) (N:ℕ) (hi:N≤b.eval v) (reads:p.safe v N):
    Works N (p.program b) b v raw (p.value v raw):=by
  induction p with
  | word a=>
    intro m data;have access:=singleton a a b (fun x _=>x) v m
    exact ⟨access.1.trans (data _ reads),access.2⟩
  | fixed c=>exact constant N b v raw c
  | branch x y a c ia ic=>
    by_cases eq:x.eval v=y.eval v
    · simp only [Test.safe,if_pos eq] at reads
      intro m data;simpa only [Test.program,Family.rows,Test.value,if_pos eq] using ia b v hi reads m data
    · simp only [Test.safe,if_neg eq] at reads
      intro m data;simpa only [Test.program,Family.rows,Test.value,if_neg eq] using ic b v hi reads m data
  | binary op a c ia ic=>
    exact pair_value N b op _ _ v raw hi _ _ (ia b v hi reads.1) (ic (next b) v (hi.trans (Nat.le_succ _)) reads.2)
  | sweep n op init body ih=>
    apply loop_value N n b op init _ v raw hi
    intro j hj;apply ih _ _ _ (reads j hj)
    change N≤b.up.eval (extend v j)+1;rw [Term.lifted];omega
#print axioms Test.exec
end Paper7.PermissionModulusPredicate
