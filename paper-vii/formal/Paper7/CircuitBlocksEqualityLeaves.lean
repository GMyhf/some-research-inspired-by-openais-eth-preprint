import Paper7.CircuitBlocksLocalBooleanRing

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter

def equalityInput (p ell e:ℕ) (xs:List Bool):Input:=RawFamily.binarySource (by decide:4≤252) ![p,ell,e,xs.length] xs

theorem equality_tensor:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃K d:ℕ,PrintsWithin D a f (fun n=>K*(n+1)^d) ∧
    ∀(p ell e:ℕ) (xs:List Bool),f (equalityInput p ell e xs)=Fields.word (Scalar.word p ell e (equality xs).toNat):=by
  obtain ⟨D,a,f,K,d,run_,write⟩:=physical (by decide:4≤252) Family.empty (Scalar.flagged true) Scalar.flagLimit (.var 3)
  refine ⟨D,a,f,K,d,run_,?_⟩;intro p ell e xs
  let v:Fin 4→ℕ:=![p,ell,e,xs.length]
  have out:=write v xs (Nat.zero_lt_succ _)
  have value:=Scalar.flag_word ((.var 0):Term 4) (.var 1) (.var 2) (equalTest (.var 3)) v (memory xs) xs.length _
    (detects _ v xs rfl _ le_rfl)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (out.trans value))

theorem equality_roots:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃K d:ℕ,PrintsWithin D a f (fun n=>K*(n+1)^d) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (X:Fin (wires O p*2)→Bool) (p0 ell e:ℕ),
    (∀q:(chain O p).Pin,f (equalityInput p0 ell e (packet (lhsMask O p (.inr q)) X))=
      Fields.word (Scalar.word p0 ell e ((graph O p o).lval (.inr q) (X∘edgeId O p)).toNat)) ∧
    (∀u:(chain O p).Wire,f (equalityInput p0 ell e (packet (rhsMask O p u) X))=
      Fields.word (Scalar.word p0 ell e ((graph O p o).rval u (X∘edgeId O p)).toNat)):=by
  obtain ⟨D,a,f,K,d,run_,law⟩:=equality_tensor
  refine ⟨D,a,f,K,d,run_,?_⟩;intro w g b O p o X p0 ell e;constructor
  · intro q;rw [law,copy_value];rfl
  · intro u;rw [law,subdivision_value];rfl

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.equality_roots

