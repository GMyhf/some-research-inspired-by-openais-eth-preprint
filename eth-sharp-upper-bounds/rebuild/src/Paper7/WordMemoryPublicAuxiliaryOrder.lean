import Paper7.WordMemoryPublicGateAddresses
import Paper7.WordMemorySortCircuit

/-! The chronological list of actual gate values is exactly the CNF
auxiliary numbering, including every declaration of a shared AIG. -/
namespace Paper7.WordSimulation.GateClauses

def values : {I O : Type}→(c : Block I O)→(I→Bool)→List Bool
  | _,_,.wire _,_=>[]
  | _,_,.constant b,_=>[b]
  | _,_,.binary op i j,v=>[op (v i) (v j)]
  | _,_,.seq a b,v=>values a v++values b (a.run v)
  | _,_,.fork a b,v=>values a v++values b v
  | _,_,.aig G ins _,v=>List.ofFn (aigValue G (v ∘ ins))

theorem sum_order {X Y Z : Type} (a : X≃Fin s) (b : Y≃Fin t) (f : X→Z) (g : Y→Z):
    List.ofFn (fun i=>Sum.elim f g (((a.sumCongr b).trans finSumFinEquiv).symm i))=
      (List.ofFn (f ∘ a.symm))++(List.ofFn (g ∘ b.symm)):=by
  rw [List.ofFn_add];congr 1
  · congr 1;funext i
    change Sum.elim f g ((a.sumCongr b).symm (finSumFinEquiv.symm (i.castAdd t)))=_
    rw [finSumFinEquiv_symm_apply_castAdd];rfl
  · congr 1;funext i
    change Sum.elim f g ((a.sumCongr b).symm (finSumFinEquiv.symm (Fin.natAdd s i)))=_
    rw [finSumFinEquiv_symm_apply_natAdd];rfl

theorem numbered_values {I O : Type} (c : Block I O) (v : I→Bool):
    values c v=List.ofFn (fun i=>gateValues c v ((numbered c).symm i)):=by
  induction c with
  | wire f=>rfl
  | constant x=>rfl
  | binary op i j=>rfl
  | aig G ins out=>rfl
  | seq l r a b=>
    change values l v++values r (l.run v)=_
    rw [a,b];exact (sum_order ..).symm
  | fork l r a b=>
    change values l v++values r v=_
    rw [a,b];exact (sum_order ..).symm

theorem values_length {I O : Type} (c : Block I O) (v : I→Bool):(values c v).length=c.gates:=by
  rw [numbered_values,List.length_ofFn]

theorem values_project {I O P : Type} (c : Block I O) (f : P→O) (v : I→Bool):
    values (c.project f) v=values c v:=by simp [Block.project,values]
theorem values_reindex {I O P : Type} (c : Block P O) (f : P→I) (v : I→Bool):
    values (c.reindex f) v=values c (v ∘ f):=rfl
theorem values_thread {I O P : Type} (c : Block I P) (d : Block (I ⊕ P) O) (v : I→Bool):
    values (c.thread d) v=values c v++values d (Sum.elim v (c.run v)):=rfl

theorem bank_values {I O : Type} (n : ℕ) (f : Fin n→Block I O) (v : I→Bool):
    values (Bitonic.bank n f) v=(List.ofFn (fun i=>values (f i) v)).flatten:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Bitonic.bank,values_project,values,List.ofFn_succ,List.flatten_cons,ih]

theorem vector_values {I : Type} (n : ℕ) (f : Fin n→Block I Unit) (v : I→Bool):
    values (Block.vector n f) v=(List.ofFn (fun i=>values (f i) v)).flatten:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Block.vector,values_project,values,List.ofFn_succ,List.flatten_cons,ih]

end Paper7.WordSimulation.GateClauses
#print axioms Paper7.WordSimulation.GateClauses.numbered_values
