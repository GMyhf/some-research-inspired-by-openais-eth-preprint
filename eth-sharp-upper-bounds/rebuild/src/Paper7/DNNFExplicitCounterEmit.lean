import Paper7.DNNFExplicitCounterBank

namespace Paper7.DNNF.Explicit.CounterBank
open WordSimulation.MultiTape.CounterCode Stmt

abbrev Token := Option Bool

def unary (n : ℕ) : List Token := List.replicate n (some true)++[some false]
def writeField (i : Fin 12) : Stmt Token 12 := .seq (emitKept i 9 10 (some true)) (.emit (some false))

theorem field_run (s : Store Token 12) (i : Fin 12) (i9 : i≠9) (i10 : i≠10)
    (empty9 : s.reg 9=0) (empty10 : s.reg 10=0) :
    Does (writeField i) s (10*s.reg i+4) {s with out:=s.out++unary (s.reg i)} := by
  have first:=kept s i 9 10 (some true) i9 i10 (by decide) empty9 empty10
  have last:=Does.emit ({s with out:=s.out++List.replicate (s.reg i) (some true)}:Store Token 12) (some false)
  simpa only [writeField,unary,Nat.add_assoc,show 3+1=4 from rfl,List.append_assoc] using Does.seq first last

def writeFields : List (Fin 12)→Stmt Token 12
  | []=>.skip
  | i::is=>.seq (writeField i) (writeFields is)

def fieldCode (reg : Fin 12→ℕ) (is : List (Fin 12)) : List Token := is.flatMap (fun i=>unary (reg i))
def fieldCost (reg : Fin 12→ℕ) (is : List (Fin 12)) := (is.map (fun i=>10*reg i+4)).sum+1

theorem fields_run (s : Store Token 12) (is : List (Fin 12))
    (free : ∀i∈is,i≠9 ∧ i≠10) (empty9 : s.reg 9=0) (empty10 : s.reg 10=0) :
    Does (writeFields is) s (fieldCost s.reg is) {s with out:=s.out++fieldCode s.reg is} := by
  induction is generalizing s with
  | nil=>simpa [writeFields,fieldCost,fieldCode] using Does.skip s
  | cons i is ih=>
    have safe:=free i (by simp)
    have first:=field_run s i safe.1 safe.2 empty9 empty10
    have more:=ih {s with out:=s.out++unary (s.reg i)}
      (fun j hj=>free j (by simp [hj])) empty9 empty10
    simpa only [writeFields,fieldCost,fieldCode,List.map_cons,List.sum_cons,List.flatMap_cons,
      Nat.add_assoc,List.append_assoc] using Does.seq first more

def indices (axis : Bool) : List (Fin 12) := if axis then [1,2,5,2] else [1,2,1,5]

def edgeCode (x y u v : ℕ) : List Token := unary x++unary y++unary u++unary v

def pointCode (e : Env) (u : ℕ) (axis : Bool) : List Token :=
  if axis then edgeCode e.x e.y u e.y else edgeCode e.x e.y e.x u

def writeEdge (axis : Bool) : Stmt Token 12 := writeFields (indices axis)

theorem edge_run (e : Env) (u gap t : ℕ) (out : List Token) (axis : Bool)
    (hx : e.x≤e.modulus) (hy : e.y≤e.modulus) (hu : u≤e.modulus) :
    ∃c,c≤40*e.modulus+17 ∧
      Does (writeEdge axis) (bank e u gap t out) c
        (bank e u gap t (out++pointCode e u axis)) := by
  have free:∀i∈indices axis,i≠9 ∧ i≠10:=by
    cases axis <;> simp [indices]
  have actual:=fields_run (bank e u gap t out) (indices axis) free rfl rfl
  refine ⟨fieldCost (bank e u gap t out).reg (indices axis),?_,?_⟩
  · cases axis <;> simp [fieldCost,indices,bank] <;> omega
  · cases axis <;> simpa [writeEdge,indices,fieldCode,pointCode,edgeCode,bank,List.append_assoc] using actual

theorem unary_length (n : ℕ) : (unary n).length=n+1 := by simp [unary]

theorem edgeCode_length (x y u v : ℕ) : (edgeCode x y u v).length=x+y+u+v+4 := by
  simp only [edgeCode,List.length_append,unary_length]
  omega

#print axioms fields_run
#print axioms edge_run
end Paper7.DNNF.Explicit.CounterBank
