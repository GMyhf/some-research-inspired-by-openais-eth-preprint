import Paper7.TruthComposition
import Paper7.QuadraticVerifierCount
import Mathlib.Algebra.CharP.Two

/-! Every ordinary shared Boolean gate is converted to a printed list
of at most five monomials. Two predecessor wires may coincide. -/
namespace Paper7.QuadraticVerifier.GateRows
open SharedCircuit TruthComposition
open scoped BigOperators
variable {A B I:Type}

abbrev Raw (A:Type) := List (F×List A)
def bit (b:Bool) : F := if b then 1 else 0
def eval (q:Raw A) (x:A→F) : F := (q.map fun m=>m.1*(m.2.map x).prod).sum
def rename (f:A→B) (q:Raw A) : Raw B := q.map fun m=>(m.1,m.2.map f)

theorem rename_eval (f:A→B) (q:Raw A) (x:B→F) : eval (rename f q) x=eval q (x∘f) := by
  simp [eval,rename,List.map_map,Function.comp_def]

def within (k:ℕ) (q:Raw A) := ∀m∈q,m.2.length≤k

theorem rename_within (f:A→B) (q:Raw A) (k:ℕ) (h:within k q) : within k (rename f q) := by
  intro m hm; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hm
  simpa using h t ht

def table (op:Bool→Bool→Bool) (a b:Bool) := bit (op a b)

def row {n:ℕ} (g:TruthCNF.Gate I n) : Raw (I⊕Fin (n+1)) :=
  let out:=Sum.inr (0:Fin (n+1))
  match g with
  | .input i => [(1,[out]),(1,[.inl i])]
  | .constant v => [(1,[out]),(bit v,[])]
  | .binary op i j =>
    let a:=Sum.inr i.succ
    let b:=Sum.inr j.succ
    let c:=table op false false
    let u:=table op true false-c
    let v:=table op false true-c
    let d:=table op true true-c-u-v
    [(1,[out]),(c,[]),(u,[a]),(v,[b]),(d,[a,b])]

theorem row_shape {n:ℕ} (g:TruthCNF.Gate I n) : (row g).length≤5 ∧ within 2 (row g) := by
  cases g <;> simp [row,within]

def values {n:ℕ} (x:I→Bool) (v:Fin n→Bool) : I⊕Fin n→F := Sum.elim (bit∘x) (bit∘v)

theorem row_eval {n:ℕ} (g:TruthCNF.Gate I n) (x:I→Bool) (w:Fin (n+1)→Bool) :
    eval (row g) (values x w)=bit (w 0)+bit (g.value x (fun i=>w i.succ)) := by
  cases g with
  | input i => simp [eval,row,values,TruthCNF.Gate.value]
  | constant v => simp [eval,row,values,TruthCNF.Gate.value]
  | binary op i j => cases ha:w i.succ <;> cases hb:w j.succ <;>
      simp [eval,row,values,TruthCNF.Gate.value,Function.comp_def,ha,hb,bit,table]

theorem row_zero {n:ℕ} (g:TruthCNF.Gate I n) (x:I→Bool) (w:Fin (n+1)→Bool) :
    eval (row g) (values x w)=0 ↔ w 0=g.value x (fun i=>w i.succ) := by
  rw [row_eval]
  generalize w 0=a
  generalize g.value x (fun i=>w i.succ)=b
  cases a <;> cases b <;> decide

def bump {n:ℕ} : I⊕Fin n→I⊕Fin (n+1) := Sum.map id Fin.succ

def rows : {n:ℕ}→Program (TruthCNF.Gate I) n→Fin n→Raw (I⊕Fin n)
  | _,.empty=>Fin.elim0
  | _,.push p g=>Fin.cases (row g) (fun i=>rename bump (rows p i))

theorem row_bounds {n:ℕ} (p:Program (TruthCNF.Gate I) n) (i:Fin n) :
    (rows p i).length≤5 ∧ within 2 (rows p i) := by
  induction p with
  | empty=>exact Fin.elim0 i
  | push p g ih=>
    refine Fin.cases (row_shape g) (fun k=>?_) i
    exact ⟨by simpa [rows,rename] using (ih k).1,rename_within _ _ _ (ih k).2⟩

theorem bump_values {n:ℕ} (x:I→Bool) (w:Fin (n+1)→Bool) :
    (values x w)∘bump=values x (fun i=>w i.succ) := by funext a; cases a <;> rfl

theorem rows_zero {n:ℕ} (p:Program (TruthCNF.Gate I) n) (x:I→Bool) (w:Fin n→Bool) :
    (∀i,eval (rows p i) (values x w)=0) ↔ w=p.run (TruthCNF.Gate.value x) := by
  induction p with
  | empty=>exact ⟨fun _=>funext (fun i=>Fin.elim0 i),fun _ i=>Fin.elim0 i⟩
  | push p g ih=>
    rw [Fin.forall_fin_succ]
    simp only [rows,Fin.cases_zero,Fin.cases_succ,row_zero,rename_eval,bump_values,ih]
    constructor
    · rintro ⟨now,old⟩
      funext i; refine Fin.cases ?_ (fun j=>congrFun old j) i
      change w 0=g.value x (p.run (TruthCNF.Gate.value x))
      exact now.trans (congrArg (g.value x) old)
    · intro eq; subst w; exact ⟨rfl,rfl⟩

def equations (C:Circuit I) : Fin (C.length+1)→Raw (I⊕Fin C.length) :=
  Fin.cases [(1,[]),(1,[.inr C.output])] (rows C.body)

theorem equations_zero (C:Circuit I) (x:I→Bool) (w:Fin C.length→Bool) :
    (∀i,eval (equations C i) (values x w)=0) ↔ w=C.body.run (TruthCNF.Gate.value x) ∧ C.eval x=true := by
  rw [Fin.forall_fin_succ]
  simp only [equations,Fin.cases_zero,Fin.cases_succ,rows_zero]
  have pin:eval ([(1,[]),(1,[.inr C.output])]:Raw (I⊕Fin C.length)) (values x w)=0 ↔ w C.output=true := by
    cases h:w C.output <;> simp [eval,values,Function.comp_def,h,bit]; decide
  rw [pin]; constructor
  · rintro ⟨b,rfl⟩;exact ⟨rfl,b⟩
  · rintro ⟨rfl,b⟩;exact ⟨b,rfl⟩

end Paper7.QuadraticVerifier.GateRows
#print axioms Paper7.QuadraticVerifier.GateRows.rows_zero
#print axioms Paper7.QuadraticVerifier.GateRows.equations_zero
