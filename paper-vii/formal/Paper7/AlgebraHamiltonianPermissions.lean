import Paper7.AlgebraOccurrenceCycle

/-! Every Boolean string of ordinary unit signs is assigned by the
input. On the positive subcube the literal models are precisely the
supported Hamiltonian cycles obeying all the supplied permissions.
Opposite hard unit pins leave at most the one genuine verifier witness. -/

namespace Paper7.HCPermissions

open DefinitionalCNF OrdinaryPermissions HamiltonianWitness PermanentEncoding
open scoped Classical BigOperators

noncomputable instance modelFinite {V:Type} [Fintype V] (F:CNF V) : Fintype (model F) :=
  inferInstanceAs (Fintype {x:V→Bool //Holds F x})

variable {N K:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)

abbrev EdgeVar := HamiltonianPorts.Variables G root
abbrev P := Pin (Edge G) K
abbrev Var := EdgeVar G root ⊕ P (K:=K) G

noncomputable def mark (i:P (K:=K) G) : EdgeVar G root:=HamiltonianPorts.mark G root (arc i)
noncomputable def raw (neg:Edge G→Bool) (pos:Edge G→Fin K→Bool) : CNF (Var (K:=K) G root) :=
  add (HamiltonianPorts.formula G root) (mark G root) wanted (bits neg pos)

noncomputable def cycles : model (HamiltonianPorts.formula G root) ≃ CycleSet (src G) (dst G) :=
  LinearHamiltonian.solutionEquiv (src G) (dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    root (GraphEdgeLists.all G) (GraphEdgeLists.mem_all G) (GraphEdgeLists.mem_out G)
      (GraphEdgeLists.mem_incoming G) (Nat.le_pow_clog (by decide) N)

theorem marked_bit (y:model (HamiltonianPorts.formula G root)) (e:Edge G) :
    ((cycles G root) y).val.val e=y.val (HamiltonianPorts.mark G root e) := rfl

noncomputable def availability (pos:Edge G→Fin K→Bool) : model (raw G root (fun _=>true) pos) ≃
    {z:CycleSet (src G) (dst G) //∀e,z.val.val e=true→∀j,pos e j=true} :=
  (pinned _ _ _ _).trans ((cycles G root).subtypeEquiv (fun y=>positives _ pos y.val))

noncomputable def hard (j:Fin K) (z:Edge G→Bool) :
    model (raw G root (fun e=>!(z e)) (fun e i=>if i=j then z e else true)) ≃
      {c:CycleSet (src G) (dst G) //c.val.val=z} :=
  (pinned _ _ _ _).trans ((cycles G root).subtypeEquiv (fun y=>by
    exact (pin j (HamiltonianPorts.mark G root) z y.val).trans ⟨fun h=>funext h,fun h e=>congrFun h e⟩))

theorem hard_count (j:Fin K) (z:Edge G→Bool) :
    Fintype.card (model (raw G root (fun e=>!(z e)) (fun e i=>if i=j then z e else true)))=
      if ∃c:CycleSet (src G) (dst G),c.val.val=z then 1 else 0 := by
  let Q:={c:CycleSet (src G) (dst G) //c.val.val=z}
  letI : Subsingleton Q:=⟨fun x y=>Subtype.ext (Subtype.ext (Subtype.ext (x.property.trans y.property.symm)))⟩
  rw [Fintype.card_congr (hard G root j z)]
  split
  · next h=>obtain ⟨c,hc⟩:=h;letI : Unique Q:=⟨⟨⟨c,hc⟩⟩,fun _=>Subsingleton.elim _ _⟩;exact Fintype.card_unique
  · next h=>letI : IsEmpty Q:=⟨fun q=>h ⟨q.val,q.property⟩⟩;exact Fintype.card_eq_zero

theorem boolean_cube (j:Fin K) (A:Edge G→Bool) :
    Fintype.card (model (raw G root (fun _=>true) (fun e i=>if i=j then A e else true)))=
      Fintype.card {c:CycleSet (src G) (dst G) //∀e,c.val.val e=true→A e=true} := by
  refine Fintype.card_congr ((availability G root _).trans (Equiv.subtypeEquivRight (fun c=>?_)))
  constructor
  · intro h e he;simpa using h e he j
  · intro h e he i;simp [h e he]

theorem incidences_fixed (v v':Edge G→Bool) (u u':Edge G→Fin K→Bool) :
    incidences (raw G root v u)=incidences (raw G root v' u'):=fixed_shape .. 

theorem occurrences_raw (v:Edge G→Bool) (u:Edge G→Fin K→Bool) :
    lengthSum (raw G root v u)=lengthSum (HamiltonianPorts.formula G root)+3*(Fintype.card (Edge G)+Fintype.card (Edge G)*K) := by
  rw [raw,pin_cost];simp 

#print axioms availability
#print axioms hard_count
#print axioms boolean_cube
#print axioms incidences_fixed
#print axioms occurrences_raw

end Paper7.HCPermissions
