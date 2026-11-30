import Paper7.WordMemoryPublicEventMeaning
import Paper7.WordMemoryPublicWitnessMachine

/-! One ordinary fixed source machine builds the complete gate and
copy file from clock and payload width, physically sorts the input
bank, and emits every original CNF auxiliary variable in order. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open Bitonic PublicTrace GateClauses

def sortMachine:Source 2:=
  let n:Term 2:=.var 0
  let w:Term 2:=.var 1
  sortSource n w.up.up (.constant 0) ((index (k:=2)).up.times w.up.up)

theorem sorting_plan (n w : ℕ):
    sortMachine.chunks ![n,w]=
      (trace (sort (depth n)) 0).flatMap (number ![w,0,slots (depth n)*w]):=by
  let d:=depth n
  let v:Fin 2 → ℕ:=![n,w]
  let v':=extend (extend v (slots d)) d
  have ps:Parameters.params (args ((Term.var (1:Fin 2)).up.up) (.constant 0)
      ((index (k:=2)).up.times (Term.var (1:Fin 2)).up.up)) v'=![w,0,slots d*w]:=by
    funext i;fin_cases i <;>simp [Parameters.params,args,v',Term.lifted,index_value,Term.times_value,Term.eval,v]
  change (trace (sort d) 0).flatMap (number (Parameters.params _ v'))=_
  rw [ps]

theorem sorted_result (n w : ℕ) (m : ℤ → Bool) (x : ℕ → Fin (2^w))
    (inside:Stored w 0 (slots (depth n)) m x):
    let P:=sort (depth n)
    let A:=result (sortMachine.chunks ![n,w]) m
    A.2=GateClauses.values (P.block w) (stimulus (depth n) w x) ∧ 
      Stored w 0 (slots (depth n)) A.1 (P.run x):=by
  let d:=depth n;let N:=sort d;let size:=slots d
  obtain ⟨out,kept,_⟩:=full_trace w 0 size (size*w) (by simp) (trace N 0) (trace_legal N 0 size (by simp [size])) x m inside
  have branch:=original_witness N 0 x x (fun _ _=>by simp)
  have transitions:=interpreted N 0 x x (fun _ _=>by simp)
  rw [sorting_plan];refine ⟨out.trans branch.symm,?_⟩
  intro i hi j
  have real:=kept i hi j
  have at_i:PublicTrace.execute (trace N 0) x i=N.run x i:=by simpa only [Nat.zero_add] using transitions.1 i hi
  exact real.trans (congrArg (fun z=>bits (BitVec.ofFin z) j) at_i)

def Sorts (P : Source 2):Prop:=
    ∃C e : ℕ,∀n w (m : ℤ → Bool) (x : ℕ → Fin (2^w)),
      Stored w 0 (slots (depth n)) m x → ∃t,t ≤ C*(max n w+1)^e ∧ 
      let S:=run P.machine (P.boot ![n,w] m) t
      let B:=(sort (depth n)).block w
      S.head P.output=B.gates ∧ 
      (∀a:Aux B,S.tape P.output (numbered B a).val 0=gateValues B (stimulus (depth n) w x) a) ∧ 
      Stored w 0 (slots (depth n)) (fun z=>S.tape P.ram z 0) ((sort (depth n)).run x) ∧ 
      P.machine.table.get (code (read S))=none

theorem gate_at {I O : Type} (c : Block I O) (v : I → Bool) (xs : List Bool) (same:xs=GateClauses.values c v)
    (a : Aux c) (j : Fin xs.length) (pos:j.val=(numbered c a).val):xs.get j=gateValues c v a:=by
  rw [numbered_values] at same
  have h:=List.getElem_of_eq same j.isLt
  simp only [List.getElem_ofFn] at h
  have bound:j.val<c.gates:=pos ▸ (numbered c a).isLt
  have index_:(⟨j.val,bound⟩:Fin c.gates)=numbered c a:=Fin.ext pos
  change xs[j.val]=gateValues c v ((numbered c).symm ⟨j.val,bound⟩) at h
  rw [index_,Equiv.symm_apply_apply] at h
  exact h

theorem ordinary_sort:Sorts sortMachine:=by
  obtain ⟨C,e,hw⟩:=sortMachine.physical
  refine ⟨C,e,?_⟩;intro n w m x stored
  obtain ⟨t,ht,mem,head,print_,stop⟩:=hw ![n,w] (max n w) (by intro i;fin_cases i <;>simp) m
  let N:=sort (depth n);let B:=N.block w
  let A:=result (sortMachine.chunks ![n,w]) m
  obtain ⟨aux,bank⟩:=sorted_result n w m x stored
  have size:A.2.length=B.gates:=(congrArg List.length aux).trans (values_length ..)
  refine ⟨t,ht,head.trans (congrArg Nat.cast size),?_,?_,stop⟩
  · intro a
    let i:Fin A.2.length:=⟨(numbered B a).val,by rw [size];exact (numbered B a).isLt⟩
    exact (print_ i).trans (gate_at B _ A.2 aux a i rfl)
  · intro i hi j;exact (mem _).trans (bank i hi j)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events.ordinary_sort
