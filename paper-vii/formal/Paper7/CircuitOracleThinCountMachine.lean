import Paper7.CircuitOracleThinCountStages
import Paper7.CircuitOraclePhysicalCapture

/-! One fixed original-input oracle machine performs all T+1 count
queries. Each intermediate tape is carried through physical machine
composition. The clock depends only on the input length and the
chosen fixed width and nondeterministic machines. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open Preparation WordSimulation.MultiTape ReductionLanguages

def sumFor (m : Payload.Program) (n : ℕ) (f : ℕ→ℕ) := ((digits m n).map f).sum
def inputSize (m : Payload.Program) (n : ℕ) := sumFor m n (fun j=>2*packetSize m n j+1)
def streamSize (w : ℕ→ℕ) (m : Payload.Program) (n : ℕ) := sumFor m n (fun j=>2*addressSize w m n j+1)
def mappedFee (H : WidthMachine.Computes w) (m : Payload.Program) (n : ℕ) := sumFor m n
  (fun j=>Scratch.Map.charge (packetSize m n j) (localTime H m n j) (addressSize w m n j))
def queryFee (w : ℕ→ℕ) (m : Payload.Program) (n : ℕ) := sumFor m n (fun j=>3*addressSize w m n j+3)
def ordinaryFee (H : WidthMachine.Computes w) (m : Payload.Program) (n : ℕ) :=
  work m n+inputSize m n+4+1+(mappedFee H m n+streamSize w m n+2)
def total (H : WidthMachine.Computes w) (m : Payload.Program) (n : ℕ) :=
  ordinaryFee H m n+1+(1+queryFee w m n)

def mapped (H : WidthMachine.Computes w) := Scratch.Map.device (device H) (filePort H)
def mappedOut (H : WidthMachine.Computes w) := Scratch.Map.output (device H) (filePort H)
def ordinary (H : WidthMachine.Computes w) (m : Payload.Program) := Preparation.call (warm (all m)) (port 13) (mapped H)
def streamPort (H : WidthMachine.Computes w) (m : Payload.Program) : Fin (ordinary H m).k :=
  Preparation.slot (port 13) (mappedOut H)
def counter (H : WidthMachine.Computes w) (m : Payload.Program) := Handoff.call (ordinary H m) (streamPort H m) QueryList.device
def binaryPort (H : WidthMachine.Computes w) (m : Payload.Program) :=
  Preparation.slot (streamPort H m) (Fin.last (Streams.T 0))

theorem media_size {J : Type} (xs : List J) (f : J→Word) :
    (Scratch.Map.media f xs).length=(xs.map (fun j=>2*(f j).length+1)).sum := by
  induction xs with
  | nil=>rfl
  | cons j js ih=>
    rw [List.map_cons,List.sum_cons]
    change (Scratch.Map.record (f j)++Scratch.Map.media f js).length=2*(f j).length+1+(js.map (fun i=>2*(f i).length+1)).sum
    rw [List.length_append,ih,Scratch.Map.record,List.length_append,List.length_singleton,Scratch.Map.pairs_size]

theorem prepared (H : WidthMachine.Computes w) (m : Payload.Program) (x : Input) :
    let stream:=Fields.word (Scratch.Map.media (answered w m x) (digits m x.1))
    ∃t≤ordinaryFee H m x.1,let C:=run (ordinary H m).machine ((ordinary H m).initial x) t
      (ordinary H m).stopped C ∧ C.head (streamPort H m)=0 ∧ ∀z b,C.tape (streamPort H m) z b=RawWriter.sourceCell stream z b := by
  let J:=digits m x.1
  let f:=item m x
  let g:=answered w m x
  let P:=localTime H m x.1
  let q:=Fields.word (Scratch.Map.media f J)
  have source:=batch m x (fun _=>false)
  obtain ⟨t,le,stop,head,file⟩:=warmed source
  change t≤work m x.1+(Scratch.Map.media f J).length+4 at le
  rw [media_size] at le
  simp only [f,(fun j=>(sizes m x j).2)] at le
  obtain ⟨u,lu,done,zero,bytes⟩:=Scratch.Map.executes (device H) (filePort H) J f g P (fun i _=>maps H m x i)
  rw [media_size] at lu
  simp only [Scratch.Map.spent,f,g,(fun j=>(sizes m x j).2),address_length] at lu
  obtain ⟨a,la,halt,view,_⟩:=postcall (warm (all m)) (mapped H) (port 13) x q t u stop head file done
  obtain ⟨rh,rt⟩:=view (mappedOut H)
  have bound : a≤ordinaryFee H m x.1 := la.trans (Nat.add_le_add (Nat.add_le_add_right le 1) lu)
  exact ⟨a,bound,halt,rh.trans zero,fun z b=>(congrArg (fun m=>m z b) rt).trans (bytes z b)⟩

theorem physical (H : WidthMachine.Computes w) (m : Payload.Program) (x : Input) (A : Word→Bool) :
    let ys:=(digits m x.1).map (answered w m x)
    let M:=counter H m
    ∃t≤total H m x.1,let C:=M.execute A 0 (M.initial x) t
      M.command C=.halt ∧ C.head (binaryPort H m)=ys.length ∧
      ∀z b,C.tape (binaryPort H m) z b=RawWriter.sourceCell (Fields.word (ys.map A)) z b := by
  let ys:=(digits m x.1).map (answered w m x)
  let q:=Fields.word (Scratch.Map.records ys)
  obtain ⟨t,le,ok,head,file⟩:=prepared H m x
  obtain ⟨halt,zero,data⟩:=QueryList.complete ys A
  obtain ⟨a,la,stop,view⟩:=Handoff.captured (ordinary H m) (streamPort H m) QueryList.device A x q t
    (1+QueryList.time ys) ok head file halt
  obtain ⟨rh,rt⟩:=view (Fin.last (Streams.T 0))
  have timeEq : QueryList.time ys=queryFee w m x.1 := by
    simp only [QueryList.time,ys,List.map_map,Function.comp_def,QueryList.visitFee,address_length,queryFee,sumFor]
  rw [timeEq] at la
  exact ⟨a,la.trans (Nat.add_le_add_right (Nat.add_le_add_right le 1) _),stop,rh.trans zero,
    fun z b=>(congrArg (fun m=>m z b) rt).trans (data z b)⟩

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.physical
