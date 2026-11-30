import Paper7.FinitePrecisionIndexedCNF
import Paper7.TruthPartialPins

/-! Streaming an additional list of signed pins after a genuine circuit,
in any explicit enumeration, preserves its exact witness fiber. -/

namespace Paper7.SerializedLocks

open BitStream IndexedCNF GateStream SharedCircuit DefinitionalCNF TruthComposition
open scoped BigOperators Classical

variable {I A V : Type} {G:ℕ→Type} {m n:ℕ}

def withExtra (a:Codec I) (rows:∀{k},G k→CNF (I⊕Fin (k+1))) (p:Program G n)
    (o:Fin n) (extra:CNF (I⊕Fin n)) : Run :=
  let t:=chunks (a.either (address n)).put ([[(.inr o,true)]]++extra) [false]
  go a (addressWidth n) rows p (low (addressWidth n) 0 []) t

def emit (e:I≃Fin m) (rows:∀{k},G k→CNF (I⊕Fin (k+1))) (p:Program G n)
    (o:Fin n) (extra:CNF (I⊕Fin n)) : Tape :=
  header.put m (header.put n (withExtra ((address m).via e) rows p o extra).tape)

theorem emitted (e:I≃Fin m) (rows:∀{k},G k→CNF (I⊕Fin (k+1))) (p:Program G n)
    (o:Fin n) (extra:CNF (I⊕Fin n)) :
    emit e rows p o extra=file.bits (data e n (whole rows p++[[(.inr o,true)]]++extra)) := by
  let names:=(address m).either (address n)
  have names_eq : names.put ∘ gateNames e n=(((address m).via e).either (address n)).put:=by
    funext v t;cases v <;> rfl
  unfold emit withExtra
  rw [generated _ rows p 0 (by omega)]
  have idMap : place (I:=I) (n:=n) 0 (show 0+n≤n by omega)=id:=by
    funext v;rcases v with i|j
    · rfl
    · apply congrArg Sum.inr; apply Fin.ext; exact Nat.zero_add _
  rw [idMap]
  have idRows (L:CNF (I⊕Fin n)) : rename id L=L:=by simp [rename]
  rw [idRows,←chunks_app,←List.append_assoc]
  change _=header.put m (header.put n ((BitStream.formula names).put (rename (gateNames e n) _) []))
  rw [←chunks_end,chunks_map,names_eq]

def pins (order:A≃Fin m) (n:ℕ) (a:A→Bool) : CNF ((A⊕V)⊕Fin n) :=
  List.ofFn (fun j=>[(.inl (.inl (order.symm j)),a (order.symm j))])

theorem lock_test (order:A≃Fin m) (a:A→Bool) (y:(A⊕V)⊕Fin n→Bool) :
    Holds (pins order n a) y ↔ (fun i=>y (.inl (.inl i)))=a := by
  have one (i:A) : clauseValue y [(.inl (.inl i),a i)]=true ↔ y (.inl (.inl i))=a i := by
    cases a i <;> simp [clauseValue,literalValue]
  constructor
  · intro ok
    funext i
    apply (one i).mp
    apply ok
    exact List.mem_ofFn.mpr ⟨order i,by simp⟩
  · intro eq c hc
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc
    exact (one (order.symm j)).mpr (congrFun eq _)

def formula (order:A≃Fin m) (c:Circuit (A⊕V)) (a:A→Bool) :=
  TruthCNF.withOutput c.body c.output++pins (V:=V) order c.length a

theorem original [Fintype A] (order:A≃Fin m) (c:Circuit (A⊕V)) (a:A→Bool)
    (y:(A⊕V)⊕Fin c.length→Bool) :
    Holds (formula order c a) y ↔ Holds (TruthPartialPins.formula c a) y := by
  simp only [formula,TruthPartialPins.formula,holds_append,lock_test,TruthPartialPins.pin_value]

theorem size (order:A≃Fin m) (c:Circuit (A⊕V)) (a:A→Bool) :
    (formula order c a).length≤4*c.length+1+m ∧ ∀C∈formula order c a,C.length≤3 := by
  have ht:=TruthCNF.output_size c.body c.output
  refine ⟨?_,?_⟩
  · simpa [formula,pins] using Nat.add_le_add_right ht.1 m
  · intro C hC
    rcases List.mem_append.mp hC with hl|hr
    · exact ht.2 _ hl
    · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hr; simp

#print axioms emitted
#print axioms original

end Paper7.SerializedLocks
