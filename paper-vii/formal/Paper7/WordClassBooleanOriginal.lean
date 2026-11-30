import Paper7.WordClassBooleanAdapter

namespace Paper7.WordClass

open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

theorem resized_adapter (rs : List Row) (out : Fin o→ℕ) (x : Fin n→Bool)
    (k : ℕ) (size : k=n+o+1) (a : Fin (k+1+1)→Bool)
    (source : ∀i : Fin n,a ⟨i.val,by have h:=i.isLt;omega⟩=x i) (i : Fin o) :
    (runController 1 (k+1+1) (k+(1+1+1)) (adapter n o rs out).execute a)[
      (⟨i.val,by have h:=i.isLt;omega⟩:Fin (k+(1+1+1)))]=rows 0 (Flat.external x) rs (out i) := by
  subst k
  exact controller_adapts rs out x a source i

theorem emit_values (rs : List Row) (out : Fin o→ℕ) (x : Fin n→Bool) (op data : Fin 1→Bool) (i : Fin o) :
    let d:=adapter n o rs out
    let j:Fin (registers d):=⟨i.val,by rw [adapter_regs];have hi:=i.isLt;omega⟩
    executeAt d (Sum.elim (Sum.elim (fun l=>start d x (.reg l)) op) data) (.inl j)=
      rows 0 (Flat.external x) rs (out i) := by
  let d:=adapter n o rs out
  let S:=Sum.elim (Sum.elim (fun j : Fin (registers d)=>start d x (.reg j)) op) data
  let a:=S ∘ (argsEquiv 1 (registers d)).symm
  have k := adapter_regs (n:=n) rs out
  have loaded (j : Fin n) :
      a ⟨j.val,by change j.val<registers (adapter n o rs out)+1+1;have hh:=j.isLt;omega⟩=x j := by
    let t : Fin (registers d):=⟨j.val,by change j.val<registers (adapter n o rs out);have hh:=j.isLt;omega⟩
    have eq : (argsEquiv 1 (registers d)) (Sum.inl (Sum.inl t))=
        (⟨j.val,by have hh:=t.isLt;change j.val<registers d+1+1;dsimp only [t] at hh;omega⟩:Fin (registers d+1+1)) := by rfl
    change S ((argsEquiv 1 (registers d)).symm _)=_
    rw [←eq,Equiv.symm_apply_apply]
    exact initial_origin x o j
  exact resized_adapter rs out x (registers d) k a loaded i

theorem row_to_word (rs : List Row) (out : Fin o→ℕ) (x : Fin n→Bool) (i : Fin o) :
    let d:=adapter n o rs out
    let bit:Fin d.outputs.length:=⟨i.val,by change i.val<(List.range o).length;simp⟩
    result d x 1 bit=rows 0 (Flat.external x) rs (out i) := by
  let d:=adapter n o rs out
  have k := adapter_regs (n:=n) rs out
  have fits : i.val<registers d := by have hh:=i.isLt;dsimp only [d];omega
  let j : Fin (registers d):=⟨i.val,fits⟩
  have halted : start d x (.reg (ref (registers d) d.halt (Nat.succ_pos _)))=false := by
    change originAt x (inputs n o) (ref (registers d) (n+o) _).val=false
    have inside : n+o<registers d := by change n+o<registers (adapter n o rs out);omega
    simp [ref,inside,end_origin]
  have name : (List.range o)[i.val]'(by simp)=i.val := List.getElem_range ..
  have port : ref (registers d) ((List.range o)[i.val]'(by simp)) (Nat.succ_pos _)=j := by
    rw [name];simp [j,ref,fits]
  change executeStep d (start d x) (.reg (ref (registers d) ((List.range o)[i.val]'_) _))=_
  rw [port]
  unfold executeStep
  change (if start d x (.reg (ref (registers d) d.halt _)) then _ else executeAt d (Sum.elim (Sum.elim _ _) _) (.inl j))=_
  rw [halted]
  exact emit_values rs out x _ _ i

def asWord (c : Block (Fin n) (Fin o)) :=
  adapter n o (Flat.Relative.body c) (fun i=>n+c.gates+i.val)

theorem reverse (c : Block (Fin n) (Fin o)) (x : Fin n→Bool) (i : Fin o) :
    let d:=asWord c
    let j:Fin d.outputs.length:=⟨i.val,by change i.val<(List.range o).length;simp⟩
    result d x 1 j=c.run x i := by
  have h:=row_to_word (Flat.Relative.body c) (fun j:Fin o=>n+c.gates+j.val) x i
  have v:=Flat.Relative.logical_output c (Flat.external x) i
  simpa only [Flat.external_at] using h.trans v

end Paper7.WordClass
#print axioms Paper7.WordClass.row_to_word
#print axioms Paper7.WordClass.reverse
