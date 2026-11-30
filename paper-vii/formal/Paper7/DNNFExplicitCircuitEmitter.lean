import Paper7.DNNFExplicitCounterTemplate
import Paper7.DNNFExplicitCircuitRecords

namespace Paper7.DNNF.Explicit.CircuitFile
open CounterBank WordSimulation.MultiTape.CounterCode Stmt

def writeWords : List Token→Stmt Token 12
  | []=>.skip
  | x::xs=>.seq (.emit x) (writeWords xs)

theorem words_run (s : Store Token 12) (xs : List Token) :
    Does (writeWords xs) s (xs.length+1) {s with out:=s.out++xs} := by
  induction xs generalizing s with
  | nil=>simpa [writeWords] using Does.skip s
  | cons x xs ih=>
    have a:=Does.emit s x
    have b:=ih {s with out:=s.out++[x]}
    simpa [writeWords,List.append_assoc,Nat.add_comm] using Does.seq a b

def writeInput (i j : Fin 12) : Stmt Token 12 := .seq (.emit (some false)) (writeFields [i,j])

theorem input_run (s : Store Token 12) (i j : Fin 12)
    (hi : i≠9 ∧ i≠10) (hj : j≠9 ∧ j≠10) (e9 : s.reg 9=0) (e10 : s.reg 10=0) :
    Does (writeInput i j) s (10*s.reg i+10*s.reg j+10)
      {s with out:=s.out++record ⟨0,s.reg i,s.reg j⟩} := by
  have a:=Does.emit s (some false)
  have b:=fields_run {s with out:=s.out++[some false]} [i,j]
    (by intro z hz;simp only [List.mem_cons,List.not_mem_nil,or_false] at hz;rcases hz with rfl|rfl <;> assumption) e9 e10
  have cost:1+fieldCost s.reg [i,j]=10*s.reg i+10*s.reg j+10:=by simp [fieldCost];omega
  simpa only [writeInput,cost,fieldCode,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    record,show unary 0=[some false] from rfl,List.append_assoc] using Does.seq a b

def tailWord : List Token := tail.flatMap record

theorem tail_length : tailWord.length=30 := by decide

def writeEdge (axis : Bool) : Stmt Token 12 :=
  .seq (writeInput 1 2) (.seq (if axis then writeInput 5 2 else writeInput 1 5) (writeWords tailWord))

theorem edge_run (e : Env) (u gap t : ℕ) (out : List Token) (axis : Bool)
    (hx : e.x≤e.modulus) (hy : e.y≤e.modulus) (hu : u≤e.modulus) :
    ∃c,c≤100*(e.modulus+1) ∧ Does (writeEdge axis) (bank e u gap t out) c
      (bank e u gap t (out++edgeCode ((e.x,e.y),if axis then (u,e.y) else (e.x,u)))) := by
  let s:=bank e u gap t out
  have a:=input_run s 1 2 (by decide) (by decide) rfl rfl
  let s1:Store Token 12:={s with out:=s.out++record ⟨0,e.x,e.y⟩}
  have first:Does (writeInput 1 2) s (10*e.x+10*e.y+10) s1:=a
  cases axis
  · let s2:Store Token 12:={s1 with out:=s1.out++record ⟨0,e.x,u⟩}
    have second:Does (writeInput 1 5) s1 (10*e.x+10*u+10) s2:=input_run s1 1 5 (by decide) (by decide) rfl rfl
    have third:=words_run s2 tailWord
    rw [tail_length] at third
    refine ⟨(10*e.x+10*e.y+10)+((10*e.x+10*u+10)+31),by omega,?_⟩
    simpa [writeEdge,s2,s1,s,edgeCode,edgeRecords,tailWord,List.append_assoc] using
      Does.seq first (Does.seq second third)
  · let s2:Store Token 12:={s1 with out:=s1.out++record ⟨0,u,e.y⟩}
    have second:Does (writeInput 5 2) s1 (10*u+10*e.y+10) s2:=input_run s1 5 2 (by decide) (by decide) rfl rfl
    have third:=words_run s2 tailWord
    rw [tail_length] at third
    refine ⟨(10*e.x+10*e.y+10)+((10*u+10*e.y+10)+31),by omega,?_⟩
    simpa [writeEdge,s2,s1,s,edgeCode,edgeRecords,tailWord,List.append_assoc] using
      Does.seq first (Does.seq second third)

def printer : Template.Printer := ⟨writeEdge,edgeCode,edge_run⟩

#print axioms edge_run
end Paper7.DNNF.Explicit.CircuitFile
