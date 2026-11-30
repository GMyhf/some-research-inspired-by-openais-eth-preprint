import Paper7.WordMultiTapeEmitterPhysical
import Paper7.CircuitLanguageFamilyFileHome

/-! A finite length-coordinate printer returns a conventional complete
two-track binary file, with an occupied bit for each data zero and its
physical output head at the origin. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.BinaryOutput
open CircuitLanguages CircuitLanguages.Preparation
set_option maxRecDepth 4096

def digits (x : Option Bool) (j : Fin 3):Bool:=
  if j.val=0 then x.getD false else if j.val=1 then x.isSome else false
theorem blank : digits none=fun _=>false:=by funext i;fin_cases i <;>rfl

def host (P : Printer (Option Bool) k):=UnaryLoader.fromUnary (sourceCode P) digits none
def source_ (P : Printer (Option Bool) k) (v : Fin k→ℕ):=UnaryLoader.input (b:=2) (sourceCode P) (rawValues P.scratch v)
def dual (P : Printer (Option Bool) k):=TrackPairs.machine (b:=2) (host P)
def media (P : Printer (Option Bool) k) (v : Fin k→ℕ):=TrackPairs.media (b:=2) (source_ P v)
def port (P : Printer (Option Bool) k):=TrackPairs.index (Fin.last (k+P.scratch)) (0:Fin 2)
def machine (P : Printer (Option Bool) k):=FamilyFile.Home.physical (dual P) (port P) (media P (fun _=>0)).register
def initial (P : Printer (Option Bool) k) (v : Fin k→ℕ):=FamilyFile.Home.initial (media P v) (port P)
def outputPort (P : Printer (Option Bool) k):=FamilyFile.Home.port (port P)
theorem control (P : Printer (Option Bool) k) (v : Fin k→ℕ):(media P v).register=(media P (fun _=>0)).register:=by
  simp only [media,TrackPairs.media,source_,UnaryLoader.input,Sequential.leftState,UnaryLoader.raw]
theorem zero_heads (P : Printer (Option Bool) k) (v : Fin k→ℕ) (i):(initial P v).head i=0:=by
  change (if _ then (0:ℤ) else (media P v).head _)=0
  split <;>rfl

theorem value_at (xs : List Bool) (i : Fin xs.length):
    digits (Streaming.sym none (xs.map some) i.val) 0=xs.get i:=by
  simp [digits,Streaming.sym,i.isLt,Int.not_lt.mpr (Int.ofNat_zero_le i.val)]

theorem sample (C : Config q K (b*2)) (i : Fin K) (h : Fin b) (z : ℤ) (j : Fin 2):
    (TrackPairs.media C).tape (TrackPairs.index i h) z j=C.tape i z (TrackPairs.index h j):=by simp [TrackPairs.media]

theorem executes (P : Printer (Option Bool) k) (v : Fin k→ℕ) (N : ℕ) (bound:∀i,v i≤N)
    (xs : List Bool) (file:P.text v=xs.map some):
    ∃t,t≤2*(N+P.fee.eval N+2)+6 ∧ let M:=machine P;let R:=MultiTape.run M (initial P v) t
      M.table.get (code (read R))=none ∧ R.head (outputPort P)=0 ∧
      ∀z j,R.tape (outputPort P) z j=Relativized.RawWriter.sourceCell (Fields.word xs) z j:=by
  obtain ⟨u,hu,_,head,read_,stop⟩:=ordinary P digits none blank v N bound
  let A:=host P;let C:=source_ P v;let D:=dual P;let S:=media P v;let out:=port P
  let end_:=MultiTape.run A C u
  have sim:MultiTape.run D S u=TrackPairs.media (b:=2) end_:=TrackPairs.run_exact ..
  have halt:D.table.get (code (read (MultiTape.run D S u)))=none:=by rw [sim];exact (TrackPairs.stopped _ _).mpr stop
  have pos:(MultiTape.run D S u).head out=xs.length:=by
    rw [sim];change end_.head (TrackPairs.coordinates (TrackPairs.index _ _)).1=_
    rw [TrackPairs.coordinates_index];simpa only [file,List.length_map] using head
  have bits (i : Fin xs.length):(MultiTape.run D S u).tape out i.val 0=xs.get i:=by
    rw [sim];change (TrackPairs.media (b:=2) end_).tape (TrackPairs.index (Fin.last (k+P.scratch)) (0:Fin 2)) _ _=_
    rw [sample]
    have at_:=read_ i.val (0:Fin 3)
    rw [file,value_at xs i] at at_;exact at_
  obtain ⟨t,ht,halt_,out_,all_⟩:=FamilyFile.Home.executed D S out xs u rfl halt pos bits
  have reached:=(reach D S u out).2
  rw [pos] at reached;change (xs.length:ℤ)≤0+(u:ℤ) at reached
  rw [control] at halt_ out_ all_
  exact ⟨t,by omega,halt_,out_,all_⟩

theorem uniform (P : Printer (Option Bool) k):∃C e : ℕ,∀(v : Fin k→ℕ)(N : ℕ), (∀i,v i≤N)→
    ∀xs:List Bool,P.text v=xs.map some→∃t,t≤C*(N+1)^e ∧ let R:=MultiTape.run (machine P) (initial P v) t
      (machine P).table.get (code (read R))=none ∧ R.head (outputPort P)=0 ∧
      ∀z j,R.tape (outputPort P) z j=Relativized.RawWriter.sourceCell (Fields.word xs) z j:=by
  let fee:Fee:=.add (.mul (.fixed 2) (.add (.add .input P.fee) (.fixed 2))) (.fixed 6)
  obtain ⟨C,e,poly⟩:=fee.polynomial;refine ⟨C,e,?_⟩
  intro v N h xs file;obtain ⟨t,ht,res⟩:=executes P v N h xs file
  exact ⟨t,ht.trans (poly N),res⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.BinaryOutput
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.BinaryOutput.uniform
