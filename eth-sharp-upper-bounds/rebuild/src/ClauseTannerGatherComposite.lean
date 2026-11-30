import ClauseTannerMeasured

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryCodeParams

structure GeneratedWitnesses (k : Nat) where
  leaf : TannerLeaf
  graphRank : Nat
  localRank : Nat
  builtGraph : graphRank < 2^(graphMeta k leaf).1
  builtLocal : localRank < 2^(localMeta k leaf).1

def GeneratedWitnesses.graphBytes {k : Nat} (s : GeneratedWitnesses k) :=
  mask (graphMeta k s.leaf).1 s.graphRank

def GeneratedWitnesses.localBytes {k : Nat} (s : GeneratedWitnesses k) :=
  mask (localMeta k s.leaf).1 s.localRank

def GeneratedWitnesses.raw {k : Nat} (s : GeneratedWitnesses k) :=
  pair (leafWire s.leaf) (pair s.graphBytes s.localBytes)

def GeneratedWitnesses.withMeasured {k : Nat} (s : GeneratedWitnesses k) :=
  pair (tannerMetadata s.leaf.m (s.leaf.B k))
    (pair (leafWire s.leaf) (pair s.graphBytes s.localBytes))

/-- Actual post-search packet prepends dimensions measured on the retained
original clause leaf and preserves the two physical matrix outputs. This
does not run either search or authorize those matrix bits as raw advice. -/
theorem actual_basis_measured_witnesses (k : Nat) :
    Prints (GeneratedWitnesses.raw (k:=k)) GeneratedWitnesses.withMeasured := by
  let raw := copy (GeneratedWitnesses.raw (k:=k))
  have md := raw.first.then_ ((measured_tanner k).reindex GeneratedWitnesses.leaf)
  exact md.both raw

#print axioms actual_basis_measured_witnesses
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def GeneratedWitnesses.leafGraph {k : Nat} (s : GeneratedWitnesses k) : Word :=
  pair (leafWire s.leaf) s.graphBytes

/-- Retain exact original source through both real rank searches. The
matrices are returned files read from the two executions, not taped
with the initial source. The pre/post overhead and two exact elapsed
times are explicitly separated on the same composed controller. -/
theorem gather_ranked_witnesses (k : Nat) (G L : Decider) (g : Fin G.k) (l : Fin L.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A a B b : Nat,
      ∀ (s : GeneratedWitnesses k) (t w u v : Nat),
        FileCall.Returns G g (Fields.word (leafWire s.leaf)) (Fields.word s.graphBytes) t w →
        FileCall.Returns L l (Fields.word (leafWire s.leaf)) (Fields.word s.localBytes) u v →
        let P := A*((leafWire s.leaf).length+s.graphBytes.length+1)^a
        let Q := B*(s.leafGraph.length+s.localBytes.length+1)^b
        ∃ elapsed ≤ P+t+1+(Q+u),
          FileCall.Returns Z z (Fields.word (leafWire s.leaf)) (Fields.word s.raw)
            elapsed (max (P+w) (Q+v)) := by
  let source (s : GeneratedWitnesses k) := leafWire s.leaf
  let one := copy (fun s : GeneratedWitnesses k=>pair s.graphBytes (source s))
  let initial := copy source
  have gAfter : Prints (fun s : GeneratedWitnesses k=>pair s.graphBytes (source s)) GeneratedWitnesses.leafGraph :=
    one.second.both one.first
  obtain ⟨A_,aSlot,A,a,gRun⟩ := callback initial gAfter G g
  let two := copy (fun s : GeneratedWitnesses k=>pair s.localBytes s.leafGraph)
  have lBefore : Prints (GeneratedWitnesses.leafGraph (k:=k)) source :=
    (copy GeneratedWitnesses.leafGraph).first
  have lAfter : Prints (fun s : GeneratedWitnesses k=>pair s.localBytes s.leafGraph) GeneratedWitnesses.raw :=
    two.second.first.both (two.second.second.both two.first)
  obtain ⟨B_,bSlot,B,b,lRun⟩ := callback lBefore lAfter L l
  refine ⟨call A_ aSlot B_,slot aSlot bSlot,A,a,B,b,?_⟩
  intro s t w u v hG hL P Q
  obtain ⟨x,hx,first⟩ := gRun s t w hG
  obtain ⟨y,hy,last_⟩ := lRun s u v hL
  obtain ⟨ret,hret,done⟩ := FileCall.executed A_ aSlot B_ bSlot
    (Fields.word (source s)) (Fields.word s.leafGraph) (Fields.word s.raw)
    x y (P+w) (Q+v) first last_
  exact ⟨ret,hret.trans (Nat.add_le_add (Nat.add_le_add_right hx 1) hy),done⟩

#print axioms gather_ranked_witnesses
end SharpETH.GeneralSender.ClauseBank
