import Paper7.WordMemoryCNFBlock

/-! The original processor input, predicted read words, every clocked gate
and every final register are related by an actual width-three CNF. Its
complete satisfying extension exists uniquely and delivers execution output. -/
namespace Paper7.WordSimulation.GateClauses
open DefinitionalCNF

def numbered : {I O : Type} → (c : Block I O) → Aux c ≃ Fin c.gates
  | _,_,.wire _ => finZeroEquiv.symm
  | _,_,.constant _ | _,_,.binary .. => finOneEquiv.symm
  | _,_,.seq a b => ((numbered a).sumCongr (numbered b)).trans finSumFinEquiv
  | _,_,.fork a b => ((numbered a).sumCongr (numbered b)).trans finSumFinEquiv
  | _,_,.aig _ _ _ => Equiv.refl _

end Paper7.WordSimulation.GateClauses

namespace Paper7.WordSimulation.PackedLog
open DefinitionalCNF GateClauses

def trueReplies (c : Processor s b B) (n : ℕ) (v : State s) (i : Fin n) : BitVec B :=
  let run := execute c v (fun _ => 0) n
  run.replies[i.val]'(by simp [run,replies_length])

theorem true_list (c : Processor s b B) (n : ℕ) (v : State s) :
    List.ofFn (trueReplies c n v) = (execute c v (fun _ => 0) n).replies := by
  apply List.ext_getElem
  · simp [replies_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

abbrev Var (c : Processor s b B) (n : ℕ) := (TraceIn s B n ⊕ Aux (witnessCircuit c n)) ⊕ Fin s

def outPin (c : Processor s b B) (n : ℕ) (i : Fin s) : Ref (Var c n) :=
  let ref := (diagram (witnessCircuit c n)).out (.inl i)
  (Sum.inl ref.1,ref.2)

def relation (c : Processor s b B) (n : ℕ) : CNF (Var c n) :=
  rename Sum.inl (accepted (witnessCircuit c n) (.inr ())) ++
    (List.finRange s).flatMap (fun i => copy (.inr i) (outPin c n i))

def binding (c : Processor s b B) (n : ℕ) (v : State s) (r : Fin n → BitVec B)
    (w : Aux (witnessCircuit c n) → Bool) (output : State s) : Var c n → Bool :=
  Sum.elim (Sum.elim (traceInput v r) w) output

theorem relation_iff (c : Processor s b B) (n : ℕ) (v : State s) (r : Fin n → BitVec B)
    (w : Aux (witnessCircuit c n) → Bool) (output : State s) :
    Holds (relation c n) (binding c n v r w output) ↔
      r = trueReplies c n v ∧ w = gateValues (witnessCircuit c n) (traceInput v r) ∧
        output = (execute c v (fun _ => 0) n).finalState := by
  let compiled := witnessCircuit c n
  let input := traceInput v r
  have program := witnessCircuit_correct c n v r
  have rhs : List.ofFn r = (execute c v (fun _ => 0) n).replies ↔ r = trueReplies c n v := by
    rw [←true_list,List.ofFn_inj]
  have pins (i : Fin s) : literalValue (binding c n v r w output) (outPin c n i) =
      literalValue (Sum.elim input w) ((diagram compiled).out (.inl i)) := rfl
  rw [relation,holds_append,holds_rename,flat_holds]
  change (Holds (accepted compiled (.inr ())) (Sum.elim input w) ∧ _) ↔ _
  rw [accepted_iff]
  simp only [List.mem_finRange,forall_true_left,copy_spec,pins]
  change ((w = gateValues compiled input ∧ compiled.run input (.inr ()) = true) ∧
    ∀ i,output i=reads (Sum.elim input w) (diagram compiled).out (.inl i)) ↔ _
  constructor
  · rintro ⟨⟨rfl,yes⟩,out⟩
    refine ⟨rhs.mp (program.1.mp yes),rfl,?_⟩
    have correct := output_value compiled input
    exact (funext (fun i => (out i).trans (congrFun correct (.inl i)))).trans (program.2 yes)
  · rintro ⟨resp,rfl,rfl⟩
    have yes := program.1.mpr (rhs.mpr resp)
    refine ⟨⟨rfl,yes⟩,fun i => ?_⟩
    exact (congrFun (program.2 yes) i).symm.trans (congrFun (output_value compiled input) (.inl i)).symm

theorem relation_size (c : Processor s b B) (n : ℕ) :
    (relation c n).length ≤ 4*(witnessCircuit c n).gates+1+2*s ∧
      ∀ clause ∈ relation c n,clause.length≤3 := by
  obtain ⟨count,width⟩ := accepted_size (witnessCircuit c n) (.inr ())
  constructor
  · simp [relation,rename,List.length_flatMap,copy,Nat.mul_comm, count]
  · intro clause member
    rcases List.mem_append.mp member with h | h
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      simpa using width k hk
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      exact (copy_small _ _).width clause hi

abbrev Complete (c : Processor s b B) (n : ℕ) :=
  (Fin n → BitVec B) × (Aux (witnessCircuit c n) → Bool) × State s

theorem unique_extension (c : Processor s b B) (n : ℕ) (v : State s) :
    ∃! a : Complete c n,Holds (relation c n) (binding c n v a.1 a.2.1 a.2.2) := by
  let r := trueReplies c n v
  refine ⟨⟨r,gateValues (witnessCircuit c n) (traceInput v r),(execute c v (fun _ => 0) n).finalState⟩,
    (relation_iff ..).mpr ⟨rfl,rfl,rfl⟩,?_⟩
  rintro ⟨r',w,o⟩ h
  change Holds (relation c n) (binding c n v r' w o) at h
  obtain ⟨hR,hW,hO⟩ := (relation_iff c n v r' w o).mp h
  subst r' w o
  rfl

end Paper7.WordSimulation.PackedLog
#print axioms Paper7.WordSimulation.PackedLog.relation_iff
#print axioms Paper7.WordSimulation.PackedLog.unique_extension
#print axioms Paper7.WordSimulation.PackedLog.relation_size
