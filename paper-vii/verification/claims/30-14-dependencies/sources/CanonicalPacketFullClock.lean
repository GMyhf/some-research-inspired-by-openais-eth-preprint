import CanonicalPacketExactResidue

/-! Same physical count run via the exact canonical-packet residue
and the checked Lucas receiver; query evaluation is compact Direct. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Paper7.DiagonalCompose.ChronologicalConcrete.Packet
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open DefinitionalCNF CircuitLanguages Preparation ReductionLanguages
  NativeDfsControl NativeDfsControl.Files NativeDfsActive.Direct

theorem bare_packet_count_clock (rank p H dt : Nat) (full : Bool) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ c a C e U u A b B d : Nat, ∀ q,
      let h := exactProblem p H dt full q
      let P := A*((signedBytes q).length+1)^b
      let Q := B*((pair (signedBytes q) (headerFor q p H dt full).bytes).length
        +width q p H dt+1)^d
      let P₀ := U*((signedBytes q).length+1)^u
      let S := C*(h.source.length+1)^e
      let T := c*(Dispatch.peakRequest h+1)^a
      ∃ t ≤ P+1+Q+(P₀+1+(2^h.g.E+1)*(S+784*(h.g.V+h.g.H+1)*T)),
        FileCall.Returns Z o (Fields.word (signedBytes q))
          (Fields.word (BitStream.low (q.n+1) (normalCount q) []))
          t (max P (Q+max P₀ (S+256*T))) := by
  obtain ⟨D,o,c,a,C,e,U,u,residue⟩ := actual_residue rank p H dt full
  let hdr := fun q=>headerFor q p H dt full
  let x := fun q=>packetValue q rank p H dt full
  let out := fun q=>BitStream.low (q.n+1) (normalCount q) []
  let graph := fun q=>(exactProblem p H dt full q).source
  let hdr₀ := fun q=>(ChronologicalCount.header (concrete q) q.n
    (exactProblem p H dt full q).g.p full).bytes
  have hdrPrint₀ := (actual_handoff p H dt full).then_ (snd_ graph hdr₀)
  have hdrPrint : Prints signedBytes (fun q=>(hdr q).bytes) :=
    hdrPrint₀.congr (fun q=>
      congrArg (fun w => (ChronologicalCount.header (concrete q) q.n w full).bytes)
        (width_match q p H dt full))
  have front : Prints signedBytes (fun q=>pair (signedBytes q) (hdr q).bytes) :=
    (copy signedBytes).both hdrPrint
  obtain ⟨Z,z,A,b,B,d,run⟩ :=
    from_joint_frontend signedBytes signedBytes out hdr x front D o
  refine ⟨Z,z,c,a,C,e,U,u,A,b,B,d,?_⟩
  intro q
  obtain ⟨s,hs,sword⟩ := residue q
  have read := run q s _ sword (fun f reader=>reads_packet q rank p H dt full f reader)
  have len : (NativeBinary.encode (hdr q).p (x q)).length=width q p H dt :=
    NativeBinary.encode_length _
  simp only [len] at read
  obtain ⟨t,ht,done_⟩ := read
  exact ⟨t,ht.trans (Nat.add_le_add_left hs _),done_⟩

#print axioms bare_packet_count_clock
end Paper7.DiagonalCompose.ChronologicalConcrete.Packet

