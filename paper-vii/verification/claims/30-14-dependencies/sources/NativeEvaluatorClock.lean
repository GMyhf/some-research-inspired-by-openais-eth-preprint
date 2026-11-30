import DeliveredTask02
import CP131.DiagonalNativeBackend

namespace Paper7.DiagonalCompose
open DefinitionalCNF CircuitLanguages Preparation ReductionLanguages
open NativeDfsControl NativeDfsActive.Direct
open CP131.DiagonalRaw

theorem direct_with_space (localDevice : Decider) (localPort : Fin localDevice.k) :
    ∃E : Decider, ∃eo : Fin E.k, ∃C e : Nat,
      ∀{n : Nat} (h : Problem) (F : CNF (Fin n)) (rank p H dt T W : Nat) (full : Bool),
      h.valid localDevice localPort T W →
      NativeBackend.Matches h F rank p H dt full →
      ∃t ≤ NativeBackend.fee C e h T,
        FileCall.Returns E eo (Fields.word h.source) (Fields.word (returned F rank p H dt full))
          t (C*(h.source.length+1)^e+256*W) := by
  obtain ⟨E,eo,C,e,run_⟩:=NativeDfsActive.Direct.ordinary localDevice localPort
  refine ⟨E,eo,C,e,?_⟩
  intro n h F rank p H dt T W full valid agree
  obtain ⟨t,ht,ret⟩:=run_ h T W valid
  rw [NativeBackend.scalar h F rank p H dt full agree] at ret
  exact ⟨t,ht,ret⟩

#print axioms direct_with_space
end Paper7.DiagonalCompose
