import Paper7.NativeBarrierHardPinTerminal

namespace Paper7.NativeHardPins
open DefinitionalCNF CircuitEncoding SharedCircuit
open scoped BigOperators

namespace Sparse.Index
theorem sum_push [Fintype V] [DecidableEq V] (m:Bank V) (i:ℕ) (v:V):
    (∑u,(push m i v).degree u)=(∑u,m.degree u)+1:=by
  have each (u:V):(push m i v).degree u=m.degree u+if u=v then 1 else 0:=by by_cases h:u=v <;>simp [push,h]
  simp_rw [each];rw [Finset.sum_add_distrib];simp
theorem total [Fintype V] [DecidableEq V] (n:ℕ) (f:Fin n→V):(∑u,(scan n f).degree u)=n:=by
  induction n with
  | zero=>simp [scan,empty]
  | succ n ih=>rw [scan,sum_push,ih]
end Sparse.Index

namespace Sparse
theorem degree_sum [Fintype V] [DecidableEq V] (F:CNF V):(∑v,(indexed F).degree v)=size F:=
  Index.total _ _
theorem graph_size [Fintype V] [DecidableEq V] (F:CNF V):
    Fintype.card (Copies (indexed F))≤size F ∧ Fintype.card (Edge (indexed F))≤2*size F:=by
  let P:=indexed F
  change Fintype.card (Σv,Fin (Comb.nodes (P.degree v)))≤_ ∧ Fintype.card (Σv,Fin (P.degree v) ⊕ Fin (P.degree v-3))≤_
  simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum,Finset.sum_add_distrib]
  have sum_: (∑v,P.degree v)=size F:=degree_sum F
  constructor
  · rw [←sum_];exact Finset.sum_le_sum (fun v _=>Comb.nodes_small (P.degree v))
  · have h:(∑v,(P.degree v-3))≤∑v,P.degree v:=Finset.sum_le_sum (fun _ _=>Nat.sub_le ..)
    rw [sum_] at h ⊢;omega
theorem width_size (F:CNF V) (short:∀C∈F,C.length≤3):size F≤3*F.length:=by
  unfold size
  calc
    _≤∑_c:Fin F.length,3:=Finset.sum_le_sum (fun c _=>short _ (List.getElem_mem ..))
    _=_:=by simp [Nat.mul_comm]
end Sparse

def records (c:Circuit (Fin w)):ℕ:=w+c.gates+1
theorem formula_bound (c:Circuit (Fin w)) (ps:Pins w):
    (formula c ps).length≤w+4*c.gates+1 ∧ ∀C∈formula c ps,C.length≤3:=by
  have h:=formula_size (cleaned c)
  have units_:(units ps c.gates).length≤w:= by unfold units;exact (List.length_filterMap_le ..).trans (List.length_finRange ..).le
  have g:(cleaned c).gates=c.gates:=rfl
  constructor
  · rw [formula,List.length_append];change (units ps c.gates).length+(CircuitEncoding.formula (cleaned c)).length≤_;omega
  · intro C mem
    rcases List.mem_append.mp mem with old_|new_
    · obtain ⟨i,_,eq⟩:=List.mem_filterMap.mp old_;cases a:ps i with
      | none=>simp [a] at eq
      | some b=>simp [a] at eq;subst C;simp
    · exact h.2.2 C new_
theorem linear (c:Circuit (Fin w)) (ps:Pins w):
    let F:=formula c ps
    F.length≤4*records c ∧ Sparse.size F≤12*records c ∧ Fintype.card (Sparse.Copies (Sparse.indexed F))≤12*records c ∧
      Fintype.card (Sparse.Edge (Sparse.indexed F))≤24*records c:=by
  let F:=formula c ps;have f:=formula_bound c ps;have s:=Sparse.width_size F f.2;have g:=Sparse.graph_size F
  have fl:F.length≤4*records c:=by unfold records;change (formula c ps).length≤_;omega
  change F.length≤4*records c ∧ Sparse.size F≤12*records c ∧ Fintype.card (Sparse.Copies (Sparse.indexed F))≤12*records c ∧ Fintype.card (Sparse.Edge (Sparse.indexed F))≤24*records c
  exact ⟨fl,by omega,by omega,by omega⟩

end Paper7.NativeHardPins
#print axioms Paper7.NativeHardPins.linear

