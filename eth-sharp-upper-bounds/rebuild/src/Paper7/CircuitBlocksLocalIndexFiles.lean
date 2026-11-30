import Paper7.CircuitBlocksLocalFlagFiles

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

structure IndexFile (α:Type) where
  hosts:α
  marks:α
  secrets:α
  ports:α
  masks:α
  top:α

def layout (U W h:Term k):IndexFile (Term k):=
  let a:=h.plus U;let z:=a.plus U;let pr:=z.plus W;let hr:=endRank pr U
  ⟨h,a,z,pr,hr,endRank hr W⟩

def indexFiles (W U K J owners pins h:Term k):Family k:=
  let r:=layout U W h
  .seq (flagFiles W U K J owners pins h) (.seq (rankBook r.marks r.ports U) (rankBook r.secrets r.masks W))

structure Indexed (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (m:ℤ→Bool) (h a z pr hr:ℕ):Prop extends Arrays O p j m h a z where
  portRank:RankBoard m pr (w+g) (marks O p j)
  privRank:RankBoard m hr w (hiddenBit O p j)

theorem indexed_files (W U K J owners pins h:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b)
    (wi:W.eval v=w) (dim:U.eval v=w+g) (blocks:K.eval v=b) (id_:J.eval v=j.val)
    (ownSpace:owners.eval v+(w+g)*b≤h.eval v) (pinSpace:pins.eval v+(w+g)*b≤h.eval v)
    (own:Source.Board m (owners.eval v) (w+g) b (realOwner O)) (pins_:Source.Board m (pins.eval v) (w+g) b (pinned O p)):
    let r:=layout U W h;let out:=rows 0 m ((indexFiles W U K J owners pins h).rows v)
    Indexed O p j out (h.eval v) (r.marks.eval v) (r.secrets.eval v) (r.ports.eval v) (r.masks.eval v) ∧ agree (h.eval v) out m:=by
  let r:=layout U W h;let u:=w+g
  let m1:=rows 0 m ((flagFiles W U K J owners pins h).rows v);let m2:=rows 0 m1 ((rankBook r.marks r.ports U).rows v)
  let m3:=rows 0 m2 ((rankBook r.secrets r.masks W).rows v)
  have a:r.marks.eval v=h.eval v+u:=congrArg (h.eval v+·) dim
  have z:r.secrets.eval v=r.marks.eval v+u:=congrArg (r.marks.eval v+·) dim
  have pr:r.ports.eval v=r.secrets.eval v+w:=congrArg (r.secrets.eval v+·) wi
  have hr:r.masks.eval v=r.ports.eval v+(u+1)*(u+1):=by change (endRank r.ports U).eval v=_;rw [rank_end,dim]
  obtain ⟨flags,k1⟩:=flag_files W U K J owners pins h v m O p j wi dim blocks id_ ownSpace pinSpace own pins_
  have ar:Arrays O p j m1 (h.eval v) (r.marks.eval v) (r.secrets.eval v):=flags
  obtain ⟨pb,k2⟩:=rank_written r.marks r.ports U v m1 (marks O p j) (by rw [dim];exact ar.ports) (by rw [dim,pr,z];omega)
  have sec:=ar.privateBits.keep (by rw [pr]) k2
  obtain ⟨hb,k3⟩:=rank_written r.secrets r.masks W v m2 (hiddenBit O p j) (by rw [wi];exact sec) (by rw [wi,hr,pr];omega)
  have before:agree (r.ports.eval v) m3 m1:=fun i hi=>(k3 i (by rw [hr];omega)).trans (k2 i hi)
  rw [dim] at pb;rw [wi] at hb
  simp only [indexFiles,Family.rows,rows_append];change Indexed O p j m3 _ _ _ _ _ ∧ _
  refine ⟨⟨⟨ar.home.keep ?_ before,ar.ports.keep ?_ before,ar.privateBits.keep (by rw [pr]) before⟩,pb.retain ?_ k3,hb⟩,?_⟩
  · rw [pr,z,a];change h.eval v+u≤h.eval v+u+u+w;omega
  · rw [pr,z];change r.marks.eval v+u≤r.marks.eval v+u+w;omega
  · exact hr.ge
  · intro i hi;exact (before i (by rw [pr,z,a];omega)).trans (k1 i hi)

def start (N W G K:Term k):=afterGrid (resultsAt N W G K) (unitCount W G) K
def setup (N W G K B J:Term k):Family k:=
  let U:=unitCount W G
  .seq (stage N W G K B) (indexFiles W U K J N (resultsAt N W G K) (start N W G K))

theorem original_indices (N W G K B J:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (j:Fin b)
    (wi:W.eval v=w) (gs:G.eval v=g) (blocks:K.eval v=b) (bw:B.eval v=Code.width w g) (id_:J.eval v=j.val)
    (bfit:b≤2^Code.width w g) (safe:(sourceFile O p o).length≤N.eval v) (file_:agree (sourceFile O p o).length m (memory (sourceFile O p o))):
    let U:=unitCount W G;let H:=start N W G K;let r:=layout U W H;let out:=rows 0 m ((setup N W G K B J).rows v)
    Indexed O p j out (H.eval v) (r.marks.eval v) (r.secrets.eval v) (r.ports.eval v) (r.masks.eval v) ∧ agree (N.eval v) out m:=by
  let U:=unitCount W G;let P:=resultsAt N W G K;let H:=start N W G K;let m1:=rows 0 m ((stage N W G K B).rows v)
  have u:U.eval v=w+g:=by change W.eval v+G.eval v=_;rw [wi,gs]
  have end_:H.eval v=P.eval v+(w+g)*b:=by change (afterGrid P U K).eval v=_;rw [after_value,u,blocks]
  have total:N.eval v+(w+g)*b≤H.eval v:=by
    rw [end_];change _≤(afterGrid (afterGrid (afterGrid N U K) G U) U K).eval v+_;rw [after_value,after_value,after_value,u,blocks];omega
  obtain ⟨ar,k1⟩:=original_bytes N W G K B v O p o m wi gs blocks bw bfit safe file_
  obtain ⟨indexed,k2⟩:=indexed_files W U K J N P H v m1 O p j wi u blocks id_ total end_.ge ar.owners ar.pins
  simp only [setup,Family.rows,rows_append];exact ⟨indexed,fun i hi=>(k2 i (by omega)).trans (k1 i hi)⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.original_indices

