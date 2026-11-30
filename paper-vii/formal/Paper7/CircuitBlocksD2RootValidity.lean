import Paper7.CircuitBlocksD2OriginalRing
import Paper7.NativeDfsPolynomialFiles

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsActive NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsControl NativeDfsControl.Files NativeDfsNetwork
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
abbrev Sign (g:BareGraph.Data):=Fin (g.V+g.H)→List Bool→Bool
abbrev Magnitude (g:BareGraph.Data):=Fin (g.V+g.H)→List Bool→List Bool
def entries (s:Sign g) (b:Magnitude g):Entry g:=fun i bits=>NativeJetInteger.integer (s i bits) (b i bits)
def visit (z:Task) (s:Sign z.g) (b:Magnitude z.g) (prime:z.q.Prime) (σ:Fin z.g.E→Bool) (i:Fin (z.g.V+z.g.H)):Leaf.Job:=
  let bits:=(Query.mk (problem z (entries s b)).geom σ i).ports
  ⟨z,prime,i,bits,s i bits,b i bits⟩

theorem port_length (q:Query):q.ports.length≤q.g.E:=by
  unfold Query.ports Query.spin selected NativePhysicalSlots.slots
  rw [List.length_map];exact List.length_filter_le .. |>.trans_eq List.length_finRange

theorem request_length (z:Task) (s:Sign z.g) (b:Magnitude z.g) (prime:z.q.Prime) (σ:Fin z.g.E→Bool) (i:Fin (z.g.V+z.g.H)):
    (Leaf.requested (visit z s b prime σ i)).length≤81*((graph z).source.length+1):=by
  let g:=graph z;let n:=g.source.length
  have edges:g.E≤n:=Direct.OriginalGraph.field_size g 0
  have left:g.V≤n:=Direct.OriginalGraph.field_size g 1
  have right:g.H≤n:=Direct.OriginalGraph.field_size g 2
  have archive:g.descriptor.length≤n:=by
    change _≤(Files.pair (tuple g.fields) (Files.pair g.graph.raw g.descriptor)).length
    rw [Product.pair_size,Product.pair_size];omega
  let j:=visit z s b prime σ i
  have spins:j.spins.length≤g.E:=port_length ⟨(problem z (entries s b)).geom,σ,i⟩
  change (Files.pair g.descriptor (Files.pair (CircuitEncoding.Code.field g.width i.val) j.spins)).length≤81*(n+1)
  rw [Product.pair_size,Product.pair_size,CircuitEncoding.Code.field_length]
  change 2*g.descriptor.length+(2*(7*(g.V+g.H)+24*g.E+1)+j.spins.length+1)+1≤81*(n+1)
  omega

def OriginalEntries (z:Task) (s:Sign z.g) (b:Magnitude z.g) (prime:z.q.Prime) (D:Decider) (o:Fin D.k) (height T W:ℕ):Prop:=
  ∀σ i,let j:=visit z s b prime σ i
    (Leaf.signed j).length≤height ∧ ∃t≤T,FileCall.Returns D o (Fields.word (Leaf.oldRequest j)) (Fields.word (Leaf.signed j)) t W

theorem validity (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,
    ∀(z:Task) (s:Sign z.g) (b:Magnitude z.g) (prime:z.q.Prime) (height T W:ℕ),
      OriginalEntries z s b prime D o height T W→let P:=A*((source z).length+height+1)^e
      (problem z (entries s b)).valid Z out (P+T) (P+W):=by
  obtain ⟨Z,out,C,c,used⟩:=Leaf.ordinary D o
  obtain ⟨B,d,size_⟩:=original.computes.size_bound
  have fee:PolyBound (fun n=>C*(81*(B*(n+1)^d+1)+n+1)^c):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨Z,out,A,e,?_⟩
  intro z s b prime height T W old
  dsimp only;intro σ i
  let j:=visit z s b prime σ i;let n:=(source z).length+height
  let P:=A*(n+1)^e;let Q:=C*((Leaf.requested j).length+(Leaf.signed j).length+1)^c
  obtain ⟨digitBound,t,ht,original_⟩:=old σ i
  obtain ⟨u,hu,file⟩:=used j t W original_
  have hsource:(source z).length≤n:=Nat.le_add_right ..
  have net:(graph z).source.length≤B*(n+1)^d:=(size_ z).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hsource _) _))
  have req:=(request_length z s b prime σ i).trans (Nat.mul_le_mul_left 81 (Nat.add_le_add_right net 1))
  have hheight:height≤n:=Nat.le_add_left ..
  have fits:Q≤P:=(Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add req (digitBound.trans hheight)) 1) c)).trans (pay n)
  refine ⟨u,hu.trans (Nat.add_le_add fits ht),?_⟩
  have word_:Leaf.result j=PermissionCoordinateInput.words (p z) (ell z)
      (coefficient (p z) z.q (entries s b i j.spins)):=tensor_words .. 
  rw [word_] at file
  exact space_mono file (Nat.add_le_add_right fits W)

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.validity
