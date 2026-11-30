import Paper7.GlobalParityTruthRecords

/-! The actual raw verifier CNF has an exact list interpretation over
declaration names and chronological gate numbers. Input-gate copies,
unit constants, all four binary truth rows, and the terminal unit retain
the original clause and literal order. -/
namespace Paper7.GlobalParityTruthClauses
open DefinitionalCNF SharedCircuit TruthCNF GlobalParityTruthRecords
variable {I:Type}
def previous (n:ℕ) (i:Fin n):ℕ:=n-1-i.val
def address (n:ℕ):I⊕Fin n→I⊕ℕ:=Sum.map id (previous n)
def local_ (k:ℕ):Row I→CNF (I⊕ℕ)
  | .input a=>[[(.inr k,false),(.inl a,true)],[(.inr k,true),(.inl a,false)]]
  | .constant b=>[[(.inr k,b)]]
  | .binary op i j=>[(false,false),(false,true),(true,false),(true,true)].map (fun b=>
      [(.inr (k-1-i),!b.1),(.inr (k-1-j),!b.2),(.inr k,op b.1 b.2)])
def clauses (k:ℕ):List (Row I)→CNF (I⊕ℕ)
  | []=>[]
  | r::rs=>local_ k r++clauses (k+1) rs
theorem append_ (a b:List (Row I)) (k:ℕ):clauses k (a++b)=clauses k a++clauses (k+a.length) b:=by
  induction a generalizing k with
  | nil=>simp [clauses]
  | cons r a ih=>simp only [List.cons_append,clauses,ih,List.append_assoc,List.length_cons,show k+1+a.length=k+(a.length+1) by omega]
theorem copy (n:ℕ) (i:Fin n):previous (n+1) i.succ=previous n i:=by unfold previous;rw [Fin.val_succ];omega
theorem lifted (n:ℕ) (v:I⊕Fin n):address (n+1) (liftVar v)=address n v:=by
  cases v with | inl a=>rfl | inr i=>exact congrArg Sum.inr (copy n i)
theorem inherited (F:CNF (I⊕Fin n)):rename (address (n+1)) (rename liftVar F)=rename (address n) F:=by
  unfold rename;simp only [List.map_map,Function.comp_def,lifted]
theorem gate_rows (g:Gate I n):rename (address (n+1)) (TruthCNF.gateClauses g)=local_ n (row g):=by
  cases g with
  | input a=>simp [address,previous,TruthCNF.gateClauses,local_,row,rename]
  | constant b=>simp [address,previous,TruthCNF.gateClauses,local_,row,rename]
  | binary op i j=>
    simp [address,TruthCNF.gateClauses,local_,row,rename,previous];omega
theorem body (p:Program (Gate I) n):rename (address n) (TruthCNF.encode p)=clauses 0 (file p):=by
  induction p with
  | empty=>rfl
  | @push n p g ih=>
    change rename (address (n+1)) (rename liftVar (TruthCNF.encode p)++TruthCNF.gateClauses g)=clauses 0 (file p++[row g])
    rw [show rename (address (n+1)) (rename liftVar (TruthCNF.encode p)++TruthCNF.gateClauses g)=
      rename (address (n+1)) (rename liftVar (TruthCNF.encode p))++rename (address (n+1)) (TruthCNF.gateClauses g) from List.map_append,
      inherited,ih,gate_rows,append_,size,Nat.zero_add]
    simp [clauses]
theorem original (p:Program (Gate I) n) (o:Fin n):
    rename (address n) (TruthCNF.withOutput p o)=clauses 0 (file p)++[[(.inr (previous n o),true)]]:=by
  unfold TruthCNF.withOutput
  rw [show rename (address n) (encode p++[[(.inr o,true)]])=rename (address n) (TruthCNF.encode p)++
    rename (address n) [[(.inr o,true)]] from List.map_append,body];rfl
#print axioms original
end Paper7.GlobalParityTruthClauses
