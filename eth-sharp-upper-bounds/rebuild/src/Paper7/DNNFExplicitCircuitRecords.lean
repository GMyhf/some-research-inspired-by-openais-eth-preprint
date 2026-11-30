import Paper7.DNNFExplicitPrintedEdges

namespace Paper7.DNNF.Explicit.CircuitFile
open CounterBank

structure Record where
  tag : ℕ
  first : ℕ
  second : ℕ
  deriving DecidableEq

def record (r : Record) : List Token := unary r.tag++unary r.first++unary r.second

def tail : List Record := [⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,0⟩,⟨1,5,0⟩,⟨1,0,0⟩]

def edgeRecords (e : Printed.Edge) : List Record :=
  [⟨0,e.1.1,e.1.2⟩,⟨0,e.2.1,e.2.2⟩]++tail

def edgeCode (e : Printed.Edge) : List Token := (edgeRecords e).flatMap record

def rows (es : List Printed.Edge) : List Record := ⟨2,1,0⟩::es.flatMap edgeRecords

def file (es : List Printed.Edge) : List Token := (rows es).flatMap record

def value (x : (ℕ×ℕ)→Bool) (old : List Bool) (r : Record) : Bool :=
  if r.tag=0 then x (r.first,r.second)
  else if r.tag=1 then !(old[r.first]?.getD false && old[r.second]?.getD false)
  else if r.tag=2 then decide (r.first≠0) else false

def step (x : (ℕ×ℕ)→Bool) (old : List Bool) (r : Record) := value x old r::old

def execute (x : (ℕ×ℕ)→Bool) (rs : List Record) (old : List Bool) := rs.foldl (step x) old

theorem one_edge (x : (ℕ×ℕ)→Bool) (e : Printed.Edge) (a : Bool) (old : List Bool) :
    (execute x (edgeRecords e) (a::old)).head?=some (a && (x e.1 || x e.2)) := by
  cases a <;> cases ha:x e.1 <;> cases hb:x e.2 <;>
    simp [execute,edgeRecords,tail,step,value,ha,hb]

theorem length_edge (e : Printed.Edge) : (edgeRecords e).length=7 := rfl

theorem execute_length (x : (ℕ×ℕ)→Bool) (rs : List Record) (old : List Bool) :
    (execute x rs old).length=rs.length+old.length := by
  induction rs generalizing old with
  | nil=>simp [execute]
  | cons r rs ih=>
    change (execute x rs (step x old r)).length=_
    rw [ih]
    simp [step]
    omega

theorem edges_result (x : (ℕ×ℕ)→Bool) (es : List Printed.Edge) (a : Bool) (old : List Bool) :
    (execute x (es.flatMap edgeRecords) (a::old)).head?=
      some (a && es.all (fun e=>x e.1 || x e.2)) := by
  induction es generalizing a old with
  | nil=>simp [execute]
  | cons e es ih=>
    let next:=execute x (edgeRecords e) (a::old)
    have head:next.head?=some (a && (x e.1 || x e.2)):=one_edge x e a old
    have split:∃rest,next=(a && (x e.1 || x e.2))::rest:=by
      cases eq:next with
      | nil=>simp [eq] at head
      | cons b rest=>simp only [eq,List.head?_cons,Option.some.injEq] at head;exact ⟨rest,by rw [head]⟩
    obtain ⟨rest,eq⟩:=split
    simp only [List.flatMap_cons,execute,List.foldl_append]
    change (execute x (es.flatMap edgeRecords) next).head?=_
    rw [eq,ih]
    simp [Bool.and_assoc]

theorem complete (x : (ℕ×ℕ)→Bool) (es : List Printed.Edge) :
    (execute x (rows es) []).head?=some (es.all (fun e=>x e.1 || x e.2)) := by
  change (execute x (es.flatMap edgeRecords) [true]).head?=_
  simpa using edges_result x es true []

theorem rows_length (es : List Printed.Edge) : (rows es).length=7*es.length+1 := by
  have count:(es.flatMap edgeRecords).length=7*es.length:=by
    induction es with
    | nil=>rfl
    | cons e es ih=>simp only [List.flatMap_cons,List.length_append,length_edge,List.length_cons,ih];omega
  simp only [rows,List.length_cons,count]

#print axioms complete
end Paper7.DNNF.Explicit.CircuitFile
