import NativeModeLegalEquiv

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Menu (Slot Wires sAt left right)
open Paper7
open ChoiceWord FinitePrecision

def Choice (m : Mode) (q : Slot m.a) :=
  ChoiceWord (sAt m.a m.d q).b.Ngh (m.d q)

def Choices (m : Mode) := ∀ q : Slot m.a, Choice m q

theorem encoded_size (m : Mode) (q : Slot m.a) (w : Choice m q) :
    (w.encodePorts).length=(pairIds (left m.a m.d) (right m.a m.d) q.1 q.2).length := by
  unfold encodePorts
  rw [lowBits_length,binomial_eq_choose,pair_count_physical]
  rfl

def encodedBlock (m : Mode) (q : Slot m.a) (w : Choice m q) :
    Fin (pairIds (left m.a m.d) (right m.a m.d) q.1 q.2).length → Bool :=
  fun i=>(w.encodePorts).get (Fin.cast (encoded_size m q w).symm i)

theorem encodedBlock_list (m : Mode) (q : Slot m.a) (w : Choice m q) :
    List.ofFn (encodedBlock m q w)=w.encodePorts := by
  apply List.ext_getElem
  · rw [List.length_ofFn,encoded_size]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

def encodedRoot (m : Mode) (w : Choices m) : Wires m.a m.d→Bool :=
  (allBlockWords m).symm (fun q=>encodedBlock m q (w q))

theorem decoded_encodedRoot (m : Mode) (w : Choices m) (q : Slot m.a) :
    m.decoded (encodedRoot m w) q=some (w q) := by
  unfold Mode.decoded
  rw [block_bytes,encodedRoot,Equiv.apply_symm_apply,encodedBlock_list]
  exact decode_ports_encode _

theorem encodedRoot_of_decoded (m : Mode) (x : Wires m.a m.d→Bool)
    (w : Choices m) (h : ∀ q, m.decoded x q=some (w q)) :
    encodedRoot m w=x := by
  apply (allBlockWords m).injective
  unfold encodedRoot
  rw [Equiv.apply_symm_apply]
  funext q
  apply List.ofFn_injective
  rw [encodedBlock_list,←block_bytes]
  exact accepted_port_reencode (h q)

def all_legal_equiv (m : Mode) :
    Choices m ≃ {x : Wires m.a m.d→Bool // ∀ q, (m.decoded x q).isSome} :=
  Equiv.ofBijective (fun w=>⟨encodedRoot m w,fun q=>by rw [decoded_encodedRoot];rfl⟩) (by
    constructor
    · intro w v h
      funext q
      apply Option.some.inj
      simpa only [decoded_encodedRoot] using congrArg (fun x=>m.decoded x q) (congrArg Subtype.val h)
    · intro z
      let f (q : Slot m.a) := (m.decoded z.val q).get (z.property q)
      have h (q : Slot m.a) : m.decoded z.val q=some (f q) := by
        exact (Option.some_get (z.property q)).symm
      exact ⟨f,Subtype.ext (encodedRoot_of_decoded m z.val f h)⟩)

#print axioms encoded_size
#print axioms encodedBlock_list
#print axioms decoded_encodedRoot
#print axioms encodedRoot_of_decoded
#print axioms all_legal_equiv
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

