import Paper7.DNNFExplicitNativeJoinedRecord
import Paper7.PermissionBareJoinTape
import Paper7.NativeBinaryMemory

/-! A single fixed ordinary transducer receives the original bare
signed CNF and prints that self-delimiting source followed by exact
compact common-host records for both true layouts and their sign. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
open NativeLayout WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public NativeBinary
open PermissionBareVacantProgram PermissionBareRecordState PermissionBarePortLookup PermissionBareRecordTable
open PermissionExposedAutomaticLayout PermissionExposedWriting CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def rawLen:Term 7:=PermissionExposedSourceFlags.L.up.up.up
def tableLen:Term 7:=rows_.times bitsT
def dst:Term 7:=PermissionBareJoinTape.output top tableLen
def fileLen:Term 7:=rawLen.plus tableLen
def geometry:Family 7:=PermissionBareRecordTable.program record.test rows_ capT bitsT top
def body:Family 7:=.seq code (.seq geometry (PermissionBareJoinTape.program rawLen top tableLen))
noncomputable def entries (N:ℕ) [NeZero N]:=PermissionBareRecordTable.fields (charge N) (output N) (4*S N)
noncomputable def bytes (N:ℕ) [NeZero N] (z:Variable N→Bool):=PinnedFile.file N z++entries N

variable (N:ℕ) [NeZero N] (z:Variable N→Bool)
theorem prefix_:
    rawLen.eval (values N z)=(PinnedFile.file N z).length ∧ (PinnedFile.file N z).length≤top.eval (values N z):=by
  let F:=source N z;let v:=values N z
  have input:PermissionIndexedFile.write F=PinnedFile.file N z:=congrArg PermissionIndexedFile.write (typed_source ..)
  have actual:rawLen.eval v=(PermissionIndexedFile.write F).length:=by
    simp only [rawLen,values,PermissionBareLayoutContinuation.env,Term.lifted,v];rfl
  have lo:=(source_before F)
  obtain ⟨_,_,_,ad,hi⟩:=PermissionBareVacantProgram.fields F
  have place:address F≤after_.eval v:=by rw [show after_.eval v=address F+_ from hi];omega
  exact ⟨actual.trans (congrArg List.length input),(congrArg List.length input).symm.trans_le
    (lo.trans (place.trans ((frontiers v).1.trans (frontiers v).2)))⟩

theorem wrote:
    let v:=values N z;let m:=state N z
    Writes ((PermissionBareRecordTable.limit top rows_ bitsT).eval v) (top.eval v) (entries N) m
      (rows 0 m (geometry.rows v)):=by
  let v:=values N z;let m:=state N z
  obtain ⟨M,_,w⟩:=sizes_ N z
  have real:=checked_ record.test rows_ capT bitsT top v m (output N)
    (fun i hi=>(fits N z i (hi.trans_eq M)).1) (fun i hi=>(fits N z i (hi.trans_eq M)).2)
    (fun i hi y _=>(evaluated N z i (hi.trans_eq M)).2 y)
  let stream:=fun a b=>PermissionBareRecordTable.fields a (output N) b
  have same:stream (bitsT.eval v) (rows_.eval v)=entries N:=congrArg₂ stream w M
  exact Eq.mp (congrArg (fun xs=>Writes ((PermissionBareRecordTable.limit top rows_ bitsT).eval v) (top.eval v) xs m
    (rows 0 m (geometry.rows v))) same) real

theorem actual:
    let v:=values N z
    view (rows 0 (PermissionBareLayoutFile.bank (source N z)) (body.rows v)) (dst.eval v) (fileLen.eval v)=bytes N z:=by
  let v:=values N z;let m:=state N z;let post:=rows 0 m (geometry.rows v)
  obtain ⟨M,_,w⟩:=sizes_ N z
  let raw:=PinnedFile.file N z;let n:=tableLen.eval v;let start:=top.eval v;let L:=rawLen.eval v
  obtain ⟨len,lo⟩:=prefix_ N z
  have bytes_:(entries N).length=n:=by
    rw [entries,field_count,show n=rows_.eval v*bitsT.eval v from Term.times_value ..,
      show rows_.eval v=4*S N from M,show bitsT.eval v=charge N from w]
  have pay:=wrote N z
  have upper:start≤(PermissionBareRecordTable.limit top rows_ bitsT).eval v:=Nat.le_add_right ..
  have original:view post 0 L=raw:=by
    rw [show L=raw.length from len]
    apply Eq.trans _ (memory_view raw)
    apply view_congr;intro i hi
    have lim:i<start:=hi.trans_le lo
    change post (0+i:ℕ)=memory raw (0+i:ℕ);rw [Nat.zero_add]
    exact (pay.2 _ (lim.le.trans upper) (Or.inl lim)).trans ((loaded N z).2 i hi)
  have printed:view post start n=entries N:=(congrArg (view post start) bytes_.symm).trans pay.1
  have output_:=PermissionBareJoinTape.copied rawLen top tableLen v post (len.trans_le lo)
  change view (rows 0 _ (_++(_++_))) _ _=_
  rw [rows_append,rows_append]
  exact output_.trans (congrArg₂ List.append original printed)

omit N [NeZero N] z in
theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A d:ℕ,PrintsWithin D o f (fun l=>A*(l+1)^d) ∧
    ∀(N:ℕ) [NeZero N] (z:Variable N→Bool),Fields.bits (f (Fields.word (PinnedFile.file N z)))=bytes N z:=by
  obtain ⟨D,o,f,A,d,time,export_⟩:=PermissionBareSliceFile.file body dst fileLen
  refine ⟨D,o,f,A,d,time,?_⟩;intro N _ z
  have src:PermissionIndexedFile.write (source N z)=PinnedFile.file N z:=congrArg PermissionIndexedFile.write (typed_source ..)
  have bound:N*N≤(PermissionIndexedFile.write (source N z)).length:=by rw [src];exact (PinnedFile.raw_lengths N z).2
  exact (src ▸ export_ (N*N) (source N z) bound).trans (actual N z)

theorem original:PermissionIndexedFile.parse (bytes N z)=some (⟨N*N,source N z⟩,entries N):=by
  rw [bytes,←show PermissionIndexedFile.write (source N z)=PinnedFile.file N z from congrArg PermissionIndexedFile.write (typed_source ..)]
  exact PermissionIndexedFile.read .. 

end Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
#print axioms Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats.ordinary
#print axioms Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats.original
