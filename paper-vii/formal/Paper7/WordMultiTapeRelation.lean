import Paper7.WordMultiTapeExecution

/-! Full deterministic outputs and auxiliary wires as an actual width-three
Boolean relation for the ordinary machine. Each declared output position
is constrained in both directions and has its own emitted copy clauses. -/
namespace Paper7.WordSimulation.MultiTape
open GateClauses DefinitionalCNF
variable {m u q k B O : ℕ}

abbrev RelationVar (c : Block (Fin m) (Fin O)) := (Fin m ⊕ Aux c) ⊕ Fin O

def outRef (c : Block (Fin m) (Fin O)) (i : Fin O) : Ref (RelationVar c) :=
  let z := (diagram c).out i
  (.inl z.1,z.2)

def relation (c : Block (Fin m) (Fin O)) :=
  rename Sum.inl (diagram c).clauses ++ (List.finRange O).flatMap (fun i=>copy (.inr i) (outRef c i))

theorem relation_value (c : Block (Fin m) (Fin O)) (x : Fin m→Bool) (w : Aux c→Bool) (y : Fin O→Bool) :
    Holds (relation c) (Sum.elim (Sum.elim x w) y) ↔ w=gateValues c x ∧ y=c.run x := by
  simp only [relation,holds_append,holds_rename,flat_holds,List.mem_finRange,forall_true_left,copy_spec]
  change (Holds (diagram c).clauses (Sum.elim x w) ∧ ∀ i,y i=reads (Sum.elim x w) (diagram c).out i) ↔ _
  rw [exact_trace]
  apply and_congr_right
  rintro rfl
  rw [output_value,funext_iff]

theorem relation_price (c : Block (Fin m) (Fin O)) :
    (relation c).length≤4*c.gates+2*O ∧ ∀d∈relation c,d.length≤3 := by
  have bound := encode_small c (fun i=>pos (Sum.inl i : Fin m ⊕ Aux c)) Sum.inr
  constructor
  · simpa [relation,rename,copy,Nat.mul_comm,diagram] using (Nat.add_le_add_right bound.1 (O*2))
  · intro d hd
    rcases List.mem_append.mp hd with inside | outputs
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inside
      simpa using bound.width p hp
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp outputs
      exact (copy_small _ _).width d hi

def outputBlock (M : Machine q k B) (S : Start m u q k B) (T : ℕ)
    (port : Fin O→Window q k B (windowSize u T)) := (tableau M S T).project port

theorem output_relation (M : Machine q k B) (S : Start m u q k B) (T : ℕ)
    (port : Fin O→Window q k B (windowSize u T)) (x : Fin m→Bool) :
    let c := outputBlock M S T port
    (relation c).length≤4*(2+T*stepPrice q k B (windowSize u T))+2*O ∧
      (∀d∈relation c,d.length≤3) ∧
      (∀ (w : Aux c→Bool) (y : Fin O→Bool),Holds (relation c) (Sum.elim (Sum.elim x w) y) ↔
        w=gateValues c x ∧ y=pins (-(T:ℤ)) (run M (initial S x) T) ∘ port) ∧
      ∃! p : (Aux c→Bool) × (Fin O→Bool),Holds (relation c) (Sum.elim (Sum.elim x p.1) p.2) := by
  let c := outputBlock M S T port
  have size : c.gates≤2+T*stepPrice q k B (windowSize u T) := (Block.gates_project _ _).le.trans (tableau_price ..)
  have real : c.run x=pins (-(T:ℤ)) (run M (initial S x) T) ∘ port := congrArg (fun h=>h ∘ port) (tableau_value M S T x)
  refine ⟨(relation_price c).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 size) _),(relation_price c).2,?_,?_⟩
  · intro w y
    rw [relation_value]
    exact and_congr_right (fun _=>by rw [real])
  · refine ⟨⟨gateValues c x,c.run x⟩,(relation_value ..).mpr ⟨rfl,rfl⟩,?_⟩
    rintro ⟨v,y⟩ ok
    obtain ⟨rfl,rfl⟩ := (relation_value ..).mp ok
    rfl

end Paper7.WordSimulation.MultiTape
#print axioms Paper7.WordSimulation.MultiTape.output_relation
