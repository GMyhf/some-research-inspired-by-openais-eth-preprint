import Paper7.FinitePrecisionStreamLocks
import Paper7.FinitePrecisionIndexedPrograms
import Paper7.FullBoxVerifier
import Paper7.UniversalOutput

/-! Complete public-alphabet support verifier and its data-pinned file.
The indexed verifier for universal descriptions uses the same stream. -/

namespace Paper7.SerializedBox

open BitStream IndexedCNF SharedCircuit TruthComposition FullBoxVerifier DefinitionalCNF
open scoped BigOperators Classical
variable {E:Type} {m B:ℕ} (order:Fin m≃E)

def dataNames : Data E B ≃ Fin (m*B) :=
  (order.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def names : Input E B ≃ Fin (m*B+m*B) :=
  ((dataNames order).sumCongr (dataNames order)).trans finSumFinEquiv

def stream (c:Circuit E) : Tape :=
  let t:=compile (B:=B) order c
  (BitStream.circuit ((address (m*B+m*B)).via (names order))).bits t

theorem verifier (c:Circuit E) :
    let a:=(address (m*B+m*B)).via (names order)
    let t:=compile (B:=B) order c
    (BitStream.circuit a).parse (stream (B:=B) order c)=some (t,[]) ∧
      (stream (B:=B) order c).length≤circuitBound (c.length+m*(39*B+16)+2) (addressWidth (m*B+m*B)) := by
  let a:=(address (m*B+m*B)).via (names order)
  let t:=compile (B:=B) order c
  refine ⟨circuit_round_trip a t,?_⟩
  change ((BitStream.circuit a).bits t).length≤_
  rw [Codec.bit_length,←compile_length (B:=B) order c]
  exact circuit_bound a _ (fun _=>le_rfl) t

def locked (c:Circuit E) (a:Data E B→Bool) : Tape :=
  let t:=compile (B:=B) order c
  SerializedLocks.emit (names order) (@TruthCNF.gateClauses _) t.body t.output
    (SerializedLocks.pins (dataNames order) t.length a)

theorem pinned [Fintype E] (c:Circuit E) (a:Data E B→Bool) :
    let t:=compile (B:=B) order c
    let z:=data (names order) t.length (SerializedLocks.formula (dataNames order) t a)
    let out:=locked order c a
    file.parse out=some (z,[]) ∧ out.length≤bound (m*B+m*B) t.length (4*t.length+1+m*B) ∧
      Nat.card {y:Fin z.1⊕Fin z.2.1→Bool // Holds z.2.2 y}=
        if c.eval (support a) then ∏e,max 1 (FullBoxVerifier.weight a e) else 0 := by
  let t:=compile (B:=B) order c
  let F:=SerializedLocks.formula (dataNames order) t a
  have hfl:locked order c a=file.bits (data (names order) t.length F):=by
    unfold locked
    rw [SerializedLocks.emitted,truth_whole]
    rfl
  have hs:=SerializedLocks.size (dataNames order) t a
  dsimp only
  rw [hfl]
  refine ⟨file.parse_bits _,(file.bit_length _).le.trans ((data_bound _ _ hs.2).trans (bound_mono le_rfl le_rfl hs.1)),?_⟩
  let e:=CNFRenumber.models F (gateNames (names order) t.length)
  have eh:=Equiv.subtypeEquivRight (SerializedLocks.original (dataNames order) t a)
  exact (Nat.card_congr e.symm).trans ((Nat.card_congr eh).trans (pinned_count order c a))

def universalNames (s:ℕ) : UniversalExecution.Input s ≃ Fin ((s+1)*UniversalCodec.width s+s) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

def universal (s:ℕ) := (BitStream.circuit ((address _).via (universalNames s))).bits (UniversalOutput.verifier s)

theorem universal_file (s:ℕ) : let a:=(address _).via (universalNames s)
    (BitStream.circuit a).parse (universal s)=some (UniversalOutput.verifier s,[]) ∧
    (universal s).length≤circuitBound (UniversalOutput.verifier s).length
      (addressWidth ((s+1)*UniversalCodec.width s+s)) := by
  let a:=(address _).via (universalNames s)
  refine ⟨circuit_round_trip _ _,?_⟩
  exact ((BitStream.circuit a).bit_length _).le.trans (circuit_bound a _ (fun _=>le_rfl) _)

#print axioms verifier
#print axioms pinned
#print axioms universal_file

end Paper7.SerializedBox
