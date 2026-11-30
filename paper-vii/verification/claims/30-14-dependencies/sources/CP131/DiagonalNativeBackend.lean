import CP131.DiagonalReplyClock
import Paper7.NativeDfsRootDirectFile

/-! The existing seven-field direct-contraction machine can serve as the
actual evaluator once the geometry, local-row machine and distinguished
scalar coordinate are supplied. Its exponential enumeration fee is charged. -/
namespace Paper7.CP131.DiagonalRaw.NativeBackend
open DefinitionalCNF CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsActive.Direct

/-- The backend returns one little-endian word. The final premise identifies
its actual contraction coefficient with the mathematical diagonal scalar. -/
def Matches (h : Problem) {n : Nat} (F : CNF (Fin n)) (rank p H dt : Nat) (full : Bool) :=
  h.g.p=PermissionDiagonalSource.sourceWidth (CNFCloning.encode F) (n+1) p H dt ∧
    h.g.ell=1 ∧ (h.arr 0 0).val=(reply F rank p H dt full).val

theorem scalar {n : Nat} (h : Problem) (F : CNF (Fin n)) (rank p H dt : Nat) (full : Bool)
    (agree : Matches h F rank p H dt full) : h.answer=returned F rank p H dt full := by
  obtain ⟨width,one,entry⟩:=agree
  change (List.range h.g.ell).flatMap (fun j=>NativeBinary.encode h.g.p (h.arr j 0))=_
  rw [one]
  change NativeBinary.encode h.g.p (h.arr 0 0)++[]=returned F rank p H dt full
  rw [List.append_nil]
  change BitStream.low h.g.p (h.arr 0 0).val []=BitStream.low _ (reply F rank p H dt full).val []
  rw [entry,width]

def fee (C e : Nat) (h : Problem) (T : Nat) :=
  (2^h.g.E+1)*(C*(h.source.length+1)^e+784*(h.g.V+h.g.H+1)*T)

theorem evaluator (localDevice : Decider) (localPort : Fin localDevice.k) :
    ∃E:Decider,∃eo:Fin E.k,∃C e:Nat,∀{n:Nat} (h:Problem) (F:CNF (Fin n)) (rank p H dt T W:Nat) (full:Bool),
      h.valid localDevice localPort T W → Matches h F rank p H dt full →
      Decoder.At E eo (Fields.word h.source) (Fields.word (returned F rank p H dt full)) (fee C e h T) := by
  obtain ⟨E,eo,C,e,verified⟩:=NativeDfsActive.Direct.ordinary localDevice localPort
  refine ⟨E,eo,C,e,?_⟩
  intro n h F rank p H dt T W full localRows sameValue
  obtain ⟨t,le,done⟩:=verified h T W localRows
  rw [←scalar h F rank p H dt full sameValue]
  exact ⟨t,le,done.1,done.2.1,done.2.2.1⟩

end Paper7.CP131.DiagonalRaw.NativeBackend
#print axioms Paper7.CP131.DiagonalRaw.NativeBackend.scalar
#print axioms Paper7.CP131.DiagonalRaw.NativeBackend.evaluator
