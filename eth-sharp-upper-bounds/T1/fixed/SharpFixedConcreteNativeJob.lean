import SharpFixedConcreteNative
import SharpFixedNativeCallbackBank
import SharpFixedClauseOrdinals

namespace SharpETH.Fixed.ConcreteNative
noncomputable section
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Concrete Incidence NativeIncidence

variable {n : ℕ} {F : Formula (Fin n)}

def emittedKind (cs : List F) (i : Fin (emittedRows cs).length) : RowKind :=
  if h : i.val<cs.length then
    let C := cs.get ⟨i.val,h⟩
    .signed (ordinalLiterals C.val C.val.toList)
  else .equal

theorem emitted_clause_kind (cs : List F) (i : Fin (emittedRows cs).length)
    (ht : i.val<cs.length) (a : Fin n→Bool) :
    let C := cs.get ⟨i.val,ht⟩
    rowEval (emittedKind cs i) (ordinalBits C.val a)=true ↔
      ∃ l∈C.val,a l.1=l.2 := by
  intro C
  rw [emittedKind,dif_pos ht]
  exact ordinal_eval_eq C.val _ (fun _=>Finset.mem_toList) a

theorem emitted_chain_kind (cs : List F) (i : Fin (emittedRows cs).length)
    (ht : cs.length ≤ i.val) : emittedKind cs i = .equal := by
  simp [emittedKind, Nat.not_lt.mpr ht]

/-- Fixed k, one genuine ordinary evaluator serving the generated local
descriptor for every normalized source formula. This is the callback
contract, not the outer source-tape producer/decoder theorem. -/
theorem all_literal_callbacks (k : ℕ) :
    ∃ D : Decider, ∃ d : Fin D.k, ∃ A e : ℕ,
      ∀ {n : ℕ} {F : Formula (Fin n)} (cs : List F) (hd : cs.Nodup)
        (hc : ∀ C, C∈cs) (hn : 0<n) (hk : ∀ C : F, C.val.card≤k),
        let q:=input cs hd hc hn
        let kind:=emittedKind cs
        let bound:=concrete_arity_guard cs hd hc hn k hk
        let s:=NativeCallbackBank.nativeShape q kind (max k 3) bound
        let h:=(countingJob q (NativeCallbackBank.descriptor s n) kind).job
        let b:=NativeCallbackBank.boundTable q kind (max k 3) bound
        h.valid D d (A*(b.cap+1)^e) (A*(b.cap+1)^e) := by
  obtain ⟨D,d,A,e,go⟩ := NativeCallbackBank.literal_validity (max k 3)
  refine ⟨D,d,A,e,?_⟩
  intro n F cs hd hc hn hk
  exact go _ (emittedKind cs) (concrete_arity_guard cs hd hc hn k hk)

#print axioms emitted_clause_kind
#print axioms emitted_chain_kind
#print axioms all_literal_callbacks
end
end SharpETH.Fixed.ConcreteNative

