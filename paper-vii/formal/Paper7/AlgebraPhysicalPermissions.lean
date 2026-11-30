import Paper7.AlgebraHamiltonianPermissions
import Paper7.AlgebraOccurrenceBounds

/-! The concrete degree-three width-three Hamiltonian permission CNF
and its actual unweighted physical tensor. Every declared variable is
used, including all permission bits. -/

namespace Paper7.HCPermissions

open DefinitionalCNF OrdinaryPermissions HamiltonianWitness PermanentEncoding
open scoped BigOperators Classical

variable {N K:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)

theorem block_mem {I V:Type} [Fintype I] (f:I→CNF V) (i:I) {c:Clause V} (hc:c∈f i) :
    c∈enumerate f := by
  exact List.mem_flatten.mpr ⟨f i,List.mem_ofFn.mpr ⟨Fintype.equivFin I i,by simp⟩,hc⟩

theorem used_base {V:Type} [Fintype V] (F:CNF V) (c:CNFCloning.Clone F) :
    ∃S∈CNFCloning.encode F, (c,false)∈S := by
  refine ⟨[(c,false),(CNFCloning.next F c,true)],List.mem_append_right _ ?_,by simp⟩
  exact List.mem_ofFn.mpr ⟨Fintype.equivFin _ c,by simp⟩

theorem raw_used (v:Edge G→Bool) (u:Edge G→Fin K→Bool) :
    ∀x,0<CNFCloning.count (raw G root v u) x := by
  intro x
  rcases x with x|i
  · obtain ⟨S,hs,hx⟩:=used_base _ x
    let S':Clause (Var (K:=K) G root):=S.map (fun q=>(Sum.inl q.1,q.2))
    have h1:S'∈rename Sum.inl (HamiltonianPorts.formula G root):=List.mem_map.mpr ⟨S,hs,rfl⟩
    have h2:(Sum.inl x,false)∈S':=List.mem_map.mpr ⟨(x,false),hx,rfl⟩
    exact OccurrenceCycle.occurs_of_literal _ (List.mem_append_left _ h1) h2 rfl
  · let s:=bits v u
    have h1:[(Sum.inr i,s i)]∈gates (mark G root i) i (wanted i) (s i):=by simp [gates]
    have h2:=block_mem (fun j=>gates (mark G root j) j (wanted j) (s j)) i h1
    exact OccurrenceCycle.occurs_of_literal _ (List.mem_append_right _ h2) (List.mem_singleton_self _) rfl

noncomputable def ordinary (v:Edge G→Bool) (u:Edge G→Fin K→Bool) := OccurrenceCycle.cloned (raw G root v u)

noncomputable def sourceModels (v:Edge G→Bool) (u:Edge G→Fin K→Bool) :
    model (ordinary G root v u) ≃ model (raw G root v u) :=
  OccurrenceCycle.modelEquiv _ (raw_used G root v u)

theorem ordinary_cube (j:Fin K) (A:Edge G→Bool) :
    Fintype.card (model (ordinary G root (fun _=>true) (fun e i=>if i=j then A e else true)))=
      Fintype.card {c:CycleSet (src G) (dst G) //∀e,c.val.val e=true→A e=true} :=
  (Fintype.card_congr (sourceModels ..)).trans (boolean_cube G root j A)

theorem ordinary_hard (j:Fin K) (A:Edge G→Bool) :
    Fintype.card (model (ordinary G root (fun e=>!(A e)) (fun e i=>if i=j then A e else true)))=
      if ∃c:CycleSet (src G) (dst G),c.val.val=A then 1 else 0 :=
  (Fintype.card_congr (sourceModels ..)).trans (hard_count G root j A)

theorem ordinary_occ (v:Edge G→Bool) (u:Edge G→Fin K→Bool) :
    lengthSum (ordinary G root v u)≤3*lengthSum (HamiltonianPorts.formula G root)+9*(Fintype.card (Edge G)+Fintype.card (Edge G)*K) := by
  have hh:=OccurrenceCycle.economical_size (raw G root v u)
  rw [occurrences_raw] at hh
  change lengthSum (OccurrenceCycle.cloned (raw G root v u))≤_
  omega

theorem arity (v:Edge G→Bool) (u:Edge G→Fin K→Bool) :
    (∀c∈ordinary G root v u,c.length≤3) ∧ ∀x,CNFCloning.occurrences (ordinary G root v u) x≤3 := by
  refine ⟨OccurrenceCycle.width _ _ (by decide) ?_,OccurrenceCycle.degree_three _⟩
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hc
    simpa using (HamiltonianPorts.local_arity G root).1 t ht
  · obtain ⟨t,ht,hc⟩:=List.mem_flatten.mp hc
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> simp

#print axioms raw_used
#print axioms sourceModels
#print axioms ordinary_cube
#print axioms ordinary_hard
#print axioms ordinary_occ
#print axioms arity

end Paper7.HCPermissions
