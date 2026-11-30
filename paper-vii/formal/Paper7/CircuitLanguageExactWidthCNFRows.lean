import Paper7.CircuitLanguageExactWidthCNFCodec
import Paper7.CircuitLanguageExplicitGate

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open DefinitionalCNF CircuitEncoding SharedCircuit ExplicitGate

def named (r : ℕ):Wire (Fin w) n→Name
  | .inl x=>.inl x.val | .inr j=>.inr (r+j.val)
def route (w r a : ℕ):Name:=if a<w then .inl a else .inr (r+(a-w))
theorem routed (r : ℕ) (a : Wire (Fin w) n):route w r (Code.address a)=named r a:=by
  cases a with
  | inl x=>exact if_pos x.isLt
  | inr j=>simp [route,Code.address,named]
theorem previous (r : ℕ) (a : Wire (Fin w) n):named r (CircuitEncoding.lift a)=named (r+1) a:=by
  cases a with
  | inl x=>rfl
  | inr j=>change Sum.inr (r+(j.val+1))=Sum.inr ((r+1)+j.val);congr 1;omega

def describe : CircuitEncoding.Op (Fin w) n→Record
  | .constant b=>⟨false,false,b,false,false,false,0,0⟩
  | .unary f a=>⟨false,true,f false,f true,false,false,Code.address a,0⟩
  | .binary f a b=>⟨true,false,f false false,f false true,f true false,f true true,Code.address a,Code.address b⟩
def truth2 (g : Record) (x y : Bool):=if x then (if y then g.d else g.c) else (if y then g.b else g.a)
def group (w r : ℕ) (g : Record):CNF Name:=
  let z:Name:=.inr r
  let a:=route w (r+1) g.x;let b:=route w (r+1) g.y
  if g.t then [(false,false),(false,true),(true,false),(true,true)].map (fun p=>[(a,!p.1),(b,!p.2),(z,truth2 g p.1 p.2)])
  else if g.u then [false,true].map (fun x=>[(a,!x),(z,if x then g.b else g.a)]) else [[(z,g.a)]]
theorem group_exact (r : ℕ) (g : CircuitEncoding.Op (Fin w) n):
    rename (named r) (clauses g)=group w r (describe g):=by
  cases g with
  | constant b=>simp [clauses,describe,group,rename,named]
  | unary f a=>simp [clauses,describe,group,rename,routed,named];exact previous r a
  | binary f a b=>simp [clauses,describe,group,rename,routed,named,truth2];exact ⟨previous r a,previous r b⟩

def body : {n : ℕ}→Program (CircuitEncoding.Op (Fin w)) n→ℕ→CNF Name
  | _,.empty,_=>[]
  | _,.push p g,r=>body p (r+1)++group w r (describe g)
theorem body_exact (p : Program (CircuitEncoding.Op (Fin w)) n) (r : ℕ):
    rename (named r) (CircuitEncoding.base p)=body p r:=by
  induction p generalizing r with
  | empty=>rfl
  | push p g ih=>
    have prior:rename (named r) (rename CircuitEncoding.lift (CircuitEncoding.base p))=rename (named (r+1)) (CircuitEncoding.base p):=by
      simp only [rename,List.map_map,Function.comp_def,previous]
    change rename (named r) (rename CircuitEncoding.lift (CircuitEncoding.base p)++clauses g)=_
    rw [show ∀a b : CNF (Wire (Fin w) (_+1)),rename (named r) (a++b)=rename (named r) a++rename (named r) b from fun a b=>List.map_append,prior,ih,group_exact];rfl

def records : {n : ℕ}→Program (CircuitEncoding.Op (Fin w)) n→List Record
  | _,.empty=>[] | _,.push p g=>describe g::records p
def literalRow (B : ℕ) (g : Record):=[g.t,g.u,g.a,g.b,g.c,g.d]++Code.field B g.x++Code.field B g.y
theorem record_source (p : Program (CircuitEncoding.Op (Fin w)) n) (B : ℕ):
    Code.block B p=(records p).flatMap (literalRow B):=by
  induction p with
  | empty=>rfl
  | push p g ih=>rw [Code.block,records,List.flatMap_cons,ih];cases g <;>rfl
theorem record_count (p : Program (CircuitEncoding.Op (Fin w)) n):(records p).length=n:=by
  induction p with | empty=>rfl | push p g ih=>simp only [records,List.length_cons,ih]
theorem literal_size (B : ℕ) (g : Record):(literalRow B g).length=6+2*B:=by
  simp [literalRow,Code.field_length];omega

theorem selected (c : Circuit (Fin w)):
    rename indexName (CircuitEncoding.formula c)=body c.table 0++[[(route w 0 (Code.address c.output),true)]]:=by
  have function_: @indexName w c.gates=named 0:=by funext q;cases q <;>simp [indexName,named]
  rw [function_,routed,←body_exact]
  unfold CircuitEncoding.formula rename;simp

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.selected

