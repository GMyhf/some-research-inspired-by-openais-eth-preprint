import Paper7.NormalBarrierSparseWalshCITapeShortFiles
import Paper7.AlgebraBridgeOrdinaryCases

/-! Delimiter-aware short-state folding on long standard files. The
first record initializes the short state. Each later row replaces that
state and contributes any finite output chunk. A final chunk is
computed on reaching the first blank input cell. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RecordScan
open NativeDfsControl NativeDfsControl.Files
open Duplex (Effect)
structure Ops where
  begin_:Word→Word
  next_:Word→Word→Word
  write_:Word→Word→Word
  end_:Word→Word
structure Ordinary (f:Ops):Prop where
  begin_:Computes id f.begin_
  next_:Computes (fun a:Word×Word=>Files.pair a.1 a.2) (fun a=>f.next_ a.1 a.2)
  write_:Computes (fun a:Word×Word=>Files.pair a.1 a.2) (fun a=>f.write_ a.1 a.2)
  end_:Computes id f.end_

structure Buffer where
  seeded:Bool
  half:Bool
  closing:Bool
  state:Word
  row:Word
  pending:Word
def blank:Buffer:=⟨false,false,false,[],[],[]⟩
def bytes (m:Buffer):Word:=true::m.seeded::m.half::m.closing::Files.pair m.state (Files.pair m.row m.pending)
def code : Option Buffer→Word:=fun x=>x.elim [] bytes
def ret (s:Buffer) (take stop:Bool) (v:Option Bool:=none):Effect (Option Buffer):=⟨v,take,stop,some s⟩
def event (f:Ops) (m:Buffer) (live bit:Bool):Effect (Option Buffer):=
  if !m.pending.isEmpty then ret {m with pending:=m.pending.tail} false false (some (m.pending.headD false))
  else if m.closing then ret m false true
  else if !live then ret {m with closing:=true,pending:=f.end_ m.state} false false
  else if m.half then ret {m with half:=false,row:=m.row++[bit]} true false
  else if bit then ret {m with half:=true} true false
  else if m.seeded then ret {m with state:=f.next_ m.state m.row,row:=[],pending:=f.write_ m.state m.row} true false
  else ret {m with seeded:=true,state:=m.row,row:=[],pending:=f.begin_ m.row} true false
def driver (f:Ops):Duplex.Program (Option Buffer):=⟨none,code,rfl,
  fun s live b=>s.elim (ret blank false false) (fun m=>event f m live b)⟩

theorem bytes_length (m:Buffer): (bytes m).length=2*m.state.length+2*m.row.length+m.pending.length+6 := by
  simp only [bytes,List.length_cons,NativeDfsLeaf.Product.pair_size];omega

structure Fields {α:Type} (src:α→Word) (m:α→Buffer):Prop where
  seeded:Computes src (fun a=>[(m a).seeded])
  half:Computes src (fun a=>[(m a).half])
  closing:Computes src (fun a=>[(m a).closing])
  state:Computes src (fun a=>(m a).state)
  row:Computes src (fun a=>(m a).row)
  pending:Computes src (fun a=>(m a).pending)

theorem field_data {α:Type} {s:α→Word} {m:α→Buffer} (z:Fields s m):Computes s (bytes∘m):=
  (constant s [true]).computes.append (z.seeded.append (z.half.append (z.closing.append (z.state.both (z.row.both z.pending)))))

theorem fields {α:Type} {s:α→Word} {m:α→Buffer} (z:Computes s (bytes∘m)):Fields s m := by
  have a:Computes s (fun a=>(m a).seeded::(m a).half::(m a).closing::Files.pair (m a).state (Files.pair (m a).row (m a).pending)):=
    (ShortFiles.headTail (b:=fun _=>true) z).2
  obtain ⟨b,all_⟩:=ShortFiles.headTail a
  obtain ⟨c,all_⟩:=ShortFiles.headTail all_
  obtain ⟨d,all_⟩:=ShortFiles.headTail all_
  exact ⟨b,c,d,all_.first,all_.second.first,all_.second.second⟩

theorem give {α:Type} {s:α→Word} {m:α→Buffer} (z:Fields s m) (f:Ops) (take stop:Bool) :
    Computes s (fun a=>true::((ret (m a) take stop).signal (driver f)).body):=
  (constant s [true,false,false,take,stop]).computes.append (field_data z)
theorem bit_out {α:Type} {s:α→Word} {m:α→Buffer} (z:Fields s m) (f:Ops) {b:α→Bool} (bit:Computes s (fun a=>[b a])) :
    Computes s (fun a=>true::((ret (m a) false false (some (b a))).signal (driver f)).body):=
  (constant s [true,true]).computes.append (bit.append ((constant s [false,false]).computes.append (field_data z)))

theorem event_file {α:Type} {s:α→Word} {m:α→Buffer} {live bit:α→Bool} (f:Ops) (phys:Ordinary f)
    (z:Fields s m) (src:Computes s (fun a=>[live a])) (bv:Computes s (fun a=>[bit a])):
    Computes s (fun a=>true::((event f (m a) (live a) (bit a)).signal (driver f)).body) := by
  have yes:Computes s (fun _=>[true]):=(constant s [true]).computes
  have no:Computes s (fun _=>[false]):=(constant s [false]).computes
  have emp:Computes s (fun _=>[]):=(constant s []).computes
  have next_:= (z.state.both z.row).then_ (phys.next_.reindex (fun a=>( (m a).state,(m a).row)))
  have write_:= (z.state.both z.row).then_ (phys.write_.reindex (fun a=>((m a).state,(m a).row)))
  have init_:=z.row.then_ (phys.begin_.reindex (fun a=>(m a).row))
  have end_:=z.state.then_ (phys.end_.reindex (fun a=>(m a).state))
  have newHeader:Fields s (fun a=>{m a with seeded:=true,state:=(m a).row,row:=[],pending:=f.begin_ (m a).row}):=
    ⟨yes,z.half,z.closing,z.row,emp,init_⟩
  have newState:Fields s (fun a=>{m a with state:=f.next_ (m a).state (m a).row,row:=[],pending:=f.write_ (m a).state (m a).row}):=
    ⟨z.seeded,z.half,z.closing,next_,emp,write_⟩
  have delim:=MainUniform.Loops.choose z.seeded (give newState f true false) (give newHeader f true false)
  have half:Fields s (fun a=>{m a with half:=true}):=⟨z.seeded,yes,z.closing,z.state,z.row,z.pending⟩
  have sign:=MainUniform.Loops.choose bv (give half f true false) delim
  have more:Fields s (fun a=>{m a with half:=false,row:=(m a).row++[bit a]}):=⟨z.seeded,no,z.closing,z.state,z.row.append bv,z.pending⟩
  have data:=MainUniform.Loops.choose z.half (give more f true false) sign
  have closed:Fields s (fun a=>{m a with closing:=true,pending:=f.end_ (m a).state}):=⟨z.seeded,z.half,yes,z.state,z.row,end_⟩
  have at_:=MainUniform.Loops.choose src data (give closed f false false)
  have empty_:=MainUniform.Loops.choose z.closing (give z f false true) at_
  have rest:Fields s (fun a=>{m a with pending:=(m a).pending.tail}):=⟨z.seeded,z.half,z.closing,z.state,z.row,ShortFiles.tail_ z.pending⟩
  apply (MainUniform.Loops.choose (ShortFiles.empty_ z.pending) empty_ (bit_out rest f (ShortFiles.front z.pending))).congr
  intro a
  by_cases p:(m a).pending.isEmpty <;> by_cases c:(m a).closing <;> by_cases l:live a <;> by_cases b:(m a).half <;> by_cases k:bit a <;> by_cases r:(m a).seeded <;>
    simp only [event,p,c,l,b,k,r,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]

end Paper7.NormalBarrier.SparseWalshCI.RecordScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.RecordScan.event_file

