import Paper7.DNNFExplicitCounterRuntime
import Paper7.CircuitLanguageFamilyFileTransducer
import Paper7.WordMultiTapeCounterCopy

/-! An ordinary binary-input loader issues exactly N occupied zero bits.
The result can therefore serve as a unary length input to any subsequent
fixed arbitrary-scratch printer. The original value is never preloaded. -/
namespace Paper7.DNNF.Explicit.CompactFile.Load
open WordSimulation.MultiTape CounterCode Stmt
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Generation.CounterRuntime

def code_ : Stmt CounterBank.Token 12:=emitKept 0 9 10 (some false)
def A:=Stmt.control (Compact.bits code_)
def P:=Compact.program code_
def entry:=Compact.label code_ 0
def finish:=Compact.label code_ code_.size
def words (N : ℕ):=List.replicate N (some false : Option Bool)
def tailStore (N : ℕ):=CounterBank.startStore N (words N)
def raw:=Generation.CounterRuntime.machine A P entry
def start_ (N : ℕ):=Generation.CounterRuntime.initial A entry (BinaryLoader.binary N)
def final_ (N : ℕ):=Generation.CounterRuntime.final A P finish (BinaryLoader.binary N) (tailStore N)
theorem counted (N : ℕ):Does code_ (CounterBank.startStore N []) (10*N+3) (tailStore N):=by
  simpa only [code_,CounterBank.startStore,tailStore,words,if_pos rfl,List.nil_append] using
    kept (CounterBank.startStore N []) 0 9 10 (some false) (by decide) (by decide) (by decide) rfl rfl
theorem run_ (N : ℕ):∃t,t≤24*(N+1)^2 ∧
    WordSimulation.MultiTape.run raw (start_ N) t=final_ N ∧ raw.table.get (code (read (final_ N)))=none:=by
  have act:=Compact.ordinary (b:=1) CounterBank.digits none (counted N)
  have sim:WordSimulation.MultiTape.run (CounterCode.machine (controller A) P)
      (smallStart A P entry (BinaryLoader.value (BinaryLoader.binary N) 0)) (10*N+3)=endSmall A P finish (tailStore N):=by
    simpa only [BinaryLoader.binary_value,smallStart,endSmall,controller,Compact.target,A,P,entry,finish] using act.1
  obtain ⟨u,cap,actual,stop⟩:=Generation.CounterRuntime.run A P entry finish (BinaryLoader.binary N) _ (tailStore N) sim (Compact.halt code_)
  have lo:=BinaryLoader.binary_work N
  have size:N.size≤N:=Nat.size_le.mpr Nat.lt_two_pow_self
  have billed:=Nat.mul_le_mul_right (4*N+3) size
  exact ⟨u,by nlinarith,actual,stop⟩

theorem at_end (N : ℕ):(final_ N).head 13=N:=by
  change (endSmall A P finish (tailStore N)).head (Fin.last 12)=_
  simp only [endSmall,CounterCode.frame,Cursors.frame,Fin.lastCases_last,CounterCode.physical,Store.atPC,
    tailStore,CounterBank.startStore,words,List.length_replicate]
theorem at_bit (N : ℕ) (i : Fin N):(final_ N).tape 13 i.val 0=false:=by
  rw [final_,Generation.CounterRuntime.output]
  change CounterBank.digits (Streaming.sym none (words N) i.val) 0=false
  simp [Streaming.sym,words,i.isLt,Int.not_lt.mpr (Int.ofNat_zero_le i.val),CounterBank.digits]

theorem binary_cells (xs:List Bool) (z:ℤ) (j:Fin 2):
    BinaryLoader.input xs z j=Relativized.RawWriter.sourceCell (Fields.word xs) z j:=by
  by_cases neg:z<0
  · simp [BinaryLoader.input,Relativized.RawWriter.sourceCell,neg]
  · by_cases small:z.toNat<xs.length
    · fin_cases j <;>simp [BinaryLoader.input,Relativized.RawWriter.sourceCell,Fields.word,neg,small]
    · simp [BinaryLoader.input,Relativized.RawWriter.sourceCell,Fields.word,neg,small]

def D:Decider:=⟨_,14,raw,(start_ 0).register,0⟩
def source (N:ℕ):=Fields.word (BinaryLoader.binary N)
def unaryFile (N:ℕ):=Fields.word (List.replicate N false)
theorem actual_initial (N:ℕ):D.initial (source N)=start_ N:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;exact (Generation.CounterRuntime.input_heads A entry _ i).symm
  · funext i z j
    calc
      (D.initial (source N)).tape i z j=if i.val=0 then Relativized.RawWriter.sourceCell (source N) z j else false:=source_cells ..
      _=if i=(0:Fin 14) then BinaryLoader.input (BinaryLoader.binary N) z j else false:=?_
      _=(start_ N).tape i z j:=(Generation.CounterRuntime.input_tapes A entry _ i z j).symm
    rw [binary_cells]
    by_cases h:i=(0:Fin 14)
    · subst i;rfl
    · simp only [h,if_false,show ¬i.val=0 from fun H=>h (Fin.ext H)]
def lastPort:Fin D.k:=(13:Fin 14)
def loader:=FamilyFile.Home.decider D lastPort
def port:Fin loader.k:=FamilyFile.Home.port (13:Fin 14)
theorem prepared (N:ℕ):∃t,t≤32*(N+1)^2 ∧ let R:=WordSimulation.MultiTape.run loader.machine (loader.initial (source N)) t
    loader.stopped R ∧ R.head port=0 ∧ ∀z j,R.tape port z j=Relativized.RawWriter.sourceCell (unaryFile N) z j:=by
  obtain ⟨u,cap,run_,stop⟩:=run_ N
  let C:=D.initial (source N)
  have real:WordSimulation.MultiTape.run D.machine C u=final_ N:=by rw [show C=start_ N from actual_initial N];exact run_
  let xs:=List.replicate N false
  have len:xs.length=N:=List.length_replicate
  have ready:D.machine.table.get (code (read (WordSimulation.MultiTape.run D.machine C u)))=none:=by rw [real];exact stop
  have head:(WordSimulation.MultiTape.run D.machine C u).head lastPort=xs.length:=by rw [real,len];exact at_end N
  have payload (i:Fin xs.length):(WordSimulation.MultiTape.run D.machine C u).tape lastPort i.val 0=xs.get i:=by
    rw [real];have h:i.val<N:=len ▸ i.isLt
    rw [show xs.get i=false by simp [xs]]
    exact at_bit N ⟨i.val,h⟩
  obtain ⟨t,ht,halt,home,file⟩:=FamilyFile.Home.executed D.machine C lastPort xs u rfl ready head payload
  have eq:loader.initial (source N)=FamilyFile.Home.initial C lastPort:=by
    rw [FamilyFile.Home.initial,show C=D.initial (source N) from rfl,FamilyFile.Home.initial_raw]
    exact TrackPairs.initial (b:=2) _ _ _ _
  rw [eq]
  rw [len] at ht
  exact ⟨t,by nlinarith,halt,home,file⟩

end Paper7.DNNF.Explicit.CompactFile.Load
#print axioms Paper7.DNNF.Explicit.CompactFile.Load.prepared
