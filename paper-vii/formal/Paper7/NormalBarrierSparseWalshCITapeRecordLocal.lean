import Paper7.NormalBarrierSparseWalshCITapeRecordProgram

/-! The transition file for the parsing and grouping engine is
computed by an actual ordinary polynomial local transducer, including
the empty initial state and all punctuation checks. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RecordScan
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

theorem realized (f:Ops) (phys:Ordinary f):Duplex.Realized (driver f) := by
  let p:=driver f
  let src:=Duplex.Query.input p
  let dst:=Duplex.Query.result p
  have all_:Computes src src:=(copy src).computes
  have full:Computes src (fun q=>q.live::q.bit::q.previous::q.last::code q.state):=(ShortFiles.headTail (b:=fun _=>true) all_).2
  obtain ⟨lv,rem₁⟩:=ShortFiles.headTail full
  obtain ⟨bit,rem₂⟩:=ShortFiles.headTail rem₁
  obtain ⟨_,rem₃⟩:=ShortFiles.headTail rem₂
  obtain ⟨_,buf⟩:=ShortFiles.headTail rem₃
  let fresh:=fun q:Duplex.Query (Option Buffer)=>q.state.isNone
  have start:Computes src (fun q=>[fresh q]):=by
    apply (ShortFiles.empty_ buf).congr;intro q;dsimp only [fresh];cases q.state <;>rfl
  apply PermissionBridgeOrdinary.cases_file src dst fresh start
  · let J:={q:Duplex.Query (Option Buffer)//fresh q=false}
    let v:J→Duplex.Query (Option Buffer):=Subtype.val
    let m:=fun q:J=>(v q).state.getD blank
    have hist (q:J):(v q).state=some (m q):=by
      have h:=q.property
      change q.val.state.isNone=false at h
      dsimp only [m,v];cases eq_:q.val.state with
      | none=>rw [eq_] at h;contradiction
      | some t=>rfl
    have field_:Computes (src∘v) (bytes∘m):=(buf.reindex v).congr (fun q=>by change code (v q).state=bytes (m q);rw [hist];rfl)
    apply (event_file f phys (fields field_) (lv.reindex v) (bit.reindex v)).congr
    intro q
    change _=true::((p.tick (v q).state (v q).live (v q).bit).signal p).body
    rw [hist];rfl
  · apply (constant _ (true::((ret blank false false).signal p).body)).computes.congr
    intro q;have h:=q.property
    change q.val.state.isNone=true at h
    change _=true::((p.tick q.val.state q.val.live q.val.bit).signal p).body
    rw [Option.isNone_iff_eq_none.mp h];rfl

end Paper7.NormalBarrier.SparseWalshCI.RecordScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.RecordScan.realized

