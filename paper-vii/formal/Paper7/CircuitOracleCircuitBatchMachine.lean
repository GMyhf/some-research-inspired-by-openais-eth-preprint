import Paper7.CircuitOracleCircuitDigitAddress
import Paper7.CircuitOracleCircuitPackets
import Paper7.CircuitOracleThinCountMachine

/-! The fixed standard two-track machine clears the mapper's prior
work tapes between digit indices, builds the actual stream of padded
addresses, and submits it to the same oracle. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitCount
open Preparation ReductionLanguages WordSimulation.MultiTape Probes Gates

def digits (w : ℕ):=ThinCount.indices w (w+1)
def sum_ (w : ℕ) (f : ℕ→ℕ):=((digits w).map f).sum
def addressSize (a : Exponent) (s w j : ℕ):=(CircuitScan.size s j+3)^2*2^(a.ticks w)
def packetSize (s w : ℕ):=sum_ w (fun j=>2*CircuitScan.size s j+1)
def streamSize (a : Exponent) (s w : ℕ):=sum_ w (fun j=>2*addressSize a s w j+1)
def mapFee (a : Exponent) (s B w : ℕ):=sum_ w (fun j=>Scratch.Map.charge (CircuitScan.size s j)
  (CircuitScan.localTime a s B w j) (addressSize a s w j))
def askFee (a : Exponent) (s w : ℕ):=sum_ w (fun j=>3*addressSize a s w j+3)
def beforeFee (a : Exponent) (s B w : ℕ):=CircuitRecords.work s B w+packetSize s w+4+1+(mapFee a s B w+streamSize a s w+2)
def total (a : Exponent) (s B w : ℕ):=beforeFee a s B w+1+(1+askFee a s w)

def digit (a : Exponent):=warm (CircuitScan.digitBody a)
def mapper (a : Exponent):=Scratch.Map.device (digit a) (port 14)
def output (a : Exponent):=Scratch.Map.output (digit a) (port 14)
def prepare (a : Exponent):=Preparation.call (warm CircuitRecords.all) (port 13) (mapper a)
def stream (a : Exponent):Fin (prepare a).k:=Preparation.slot (port 13) (output a)
def machine (a : Exponent):=Handoff.call (prepare a) (stream a) QueryList.device
def result (a : Exponent):=Preparation.slot (stream a) (Fin.last (Streams.T 0))

theorem prepared (a : Exponent) (C : Gates.Circuit w) (ok:w≤(File.write C).length):
    let xs:=File.write C; let x:=Fields.word xs;let q:=Fields.word (Scratch.Map.media (CircuitScan.address a C) (digits w))
    ∃t≤beforeFee a x.1 (CircuitEncoding.Code.width w C.gates) w,let S:=run (prepare a).machine ((prepare a).initial x) t
      (prepare a).stopped S ∧ S.head (stream a)=0 ∧ ∀z b,S.tape (stream a) z b=RawWriter.sourceCell q z b:=by
  let xs:=File.write C
  let x:=Fields.word xs
  let s:=xs.length
  let B:=CircuitEncoding.Code.width w C.gates
  let f:=fun j=>CircuitScan.packet j xs
  let g:=CircuitScan.address a C
  let J:=digits w
  let P:=CircuitScan.localTime a s B w
  have fsize(j : ℕ):(f j).length=CircuitScan.size s j:=List.length_append ..
  have hsize(j : ℕ):(g j).length=addressSize a s w j:=CircuitScan.address_size a C j ok
  have source:=CircuitRecords.batch C (fun _=>false)
  obtain ⟨t,le,stop,head,file⟩:=warmed source
  change t≤CircuitRecords.work s B w+(Scratch.Map.media f J).length+4 at le
  rw [ThinCount.media_size] at le
  simp only [fsize] at le
  obtain ⟨u,lu,done,zero,bytes⟩:=Scratch.Map.executes (digit a) (port 14) J f g P (fun j _=>CircuitScan.maps a C ok j)
  rw [ThinCount.media_size] at lu
  simp only [Scratch.Map.spent,fsize,hsize] at lu
  obtain ⟨v,lv,halt,view,_⟩:=postcall (warm CircuitRecords.all) (mapper a) (port 13) x (Fields.word (Scratch.Map.media f J)) t u stop head file done
  obtain ⟨oh,ot⟩:=view (output a)
  exact ⟨v,lv.trans (Nat.add_le_add (Nat.add_le_add_right le 1) lu),halt,oh.trans zero,
    fun z b=>(congrArg (fun m=>m z b) ot).trans (bytes z b)⟩

theorem physical (a : Exponent) (C : Gates.Circuit w) (ok:w≤(File.write C).length) (A : Word→Bool):
    let x:=Fields.word (File.write C);let ys:=(digits w).map (CircuitScan.address a C)
    let M:=machine a
    ∃t≤total a x.1 (CircuitEncoding.Code.width w C.gates) w,let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (result a)=ys.length ∧ ∀z b,S.tape (result a) z b=RawWriter.sourceCell (Fields.word (ys.map A)) z b:=by
  let xs:=File.write C
  let x:=Fields.word xs
  let ys:=(digits w).map (CircuitScan.address a C)
  let q:=Fields.word (Scratch.Map.records ys)
  obtain ⟨t,le,ok_,head,file⟩:=prepared a C ok
  obtain ⟨halt,end_,data⟩:=QueryList.complete ys A
  obtain ⟨v,lv,stop,view⟩:=Handoff.captured (prepare a) (stream a) QueryList.device A x q t (1+QueryList.time ys) ok_ head file halt
  obtain ⟨rh,rt⟩:=view (Fin.last (Streams.T 0))
  have hlen(j : ℕ):(CircuitScan.address a C j).length=addressSize a xs.length w j:=CircuitScan.address_size a C j ok
  have tx:QueryList.time ys=askFee a xs.length w:=by simp only [ys,QueryList.time,List.map_map,Function.comp_def,QueryList.visitFee,hlen,askFee,sum_]
  rw [tx] at lv
  exact ⟨v,lv.trans (Nat.add_le_add_right (Nat.add_le_add_right le 1) _),stop,rh.trans end_,
    fun z b=>(congrArg (fun m=>m z b) rt).trans (data z b)⟩
end Paper7.CircuitLanguages.Relativized.Counter.CircuitCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitCount.physical

