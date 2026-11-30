import Paper7.WordMultiTapeProducerBank

/-! Attach any genuine finite-table producer of the public record file to
the evaluator. The shared producer head is rewound by the consumer. The
execution bound includes source rewind and both control handoffs. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer
open Guarded StreamCode

def producer (G : Machine q (k+1) 8) := Placement.machine (front k) allTracks G
def consumer (k : ℕ) := Placement.machine (rear k) low Physical.continuation
def hardware (G : Machine q (k+1) 8) := Sequential.machine (producer G) (consumer k) dispatch
def bootConfig (C : Config q (k+1) 8) (m : ℤ→Bool) :=
  Sequential.leftState dispatch (Placement.fill (front k) allTracks (background q k m) C)

theorem attached (G : Machine q (k+1) 8) (C : Config q (k+1) 8) (xs : List Fetch) (m : ℤ→Bool) (u : ℕ)
    (live : ∀x∈xs,x.instr≠.plain .halt) (head : (run G C u).head (Fin.last k)=(file xs).length)
    (data : ∀z j,(run G C u).tape (Fin.last k) z (Fin.castSucc j)=Printer.symbol (Streaming.sym empty (file xs) z) j)
    (halt : G.table[code (read (run G C u))]=none) :
    ∃t,t≤u+(file xs).length+(xs.map price).sum+2*(ops xs).length+13 ∧
      let R:=run (hardware G) (bootConfig C m) t
      let s:=Guarded.eval (ops xs) (Interpreter.fresh m)
      (∀z,R.tape ((rear k).slot 3) z 0=s.mem z) ∧ R.head ((rear k).slot 4)=s.out ∧
        (∀z,R.tape ((rear k).slot 4) z 0=s.stream z) ∧ (hardware G).table[code (read R)]=none := by
  let source:=run G C u
  let init:=Placement.fill (front k) allTracks (background q k m) C
  let mid:=Placement.fill (front k) allTracks (background q k m) source
  have A : run (producer G) init u=mid:=Placement.run_fill ..
  have hold : (producer G).table[code (read (run (producer G) init u))]=none:=by
    rw [A]
    apply (Placement.stopped_exact (front k) allTracks G mid).2
    rw [show Placement.restrict (front k) allTracks mid=source from Placement.restrict_fill ..]
    exact halt
  let D:=Sequential.transfer dispatch mid
  have meet : Placement.restrict (rear k) low D=Physical.resume_ xs m:=handoff source xs m head data
  obtain ⟨v,hv,memory,out,bits,done⟩:=Physical.from_end xs m live
  let dest:=run (consumer k) D v
  let answer:=run Physical.continuation (Physical.resume_ xs m) v
  have link : Placement.restrict (rear k) low dest=answer:=
    (Placement.run_exact (rear k) low Physical.continuation D v).trans (congrArg (fun c=>run Physical.continuation c v) meet)
  have stopped : (consumer k).table.get (code (read (run (consumer k) (Sequential.transfer dispatch (run (producer G) init u)) v)))=none:=by
    rw [A]
    apply (Placement.stopped_exact (rear k) low Physical.continuation dest).2
    simp only [link];exact done
  obtain ⟨t,ht,stop_,both⟩:=Sequential.stopped_composition (producer G) (consumer k) dispatch dispatch init u v hold stopped
  rw [A] at both
  change run (hardware G) (bootConfig C m) t=Sequential.rightState mid.register dest at both
  have memAt (z : ℤ) : dest.tape ((rear k).slot 3) z 0=answer.tape 3 z 0:=congrArg (fun c=>c.tape 3 z 0) link
  have outHead : dest.head ((rear k).slot 4)=answer.head 4:=congrArg (fun c=>c.head 4) link
  have outAt (z : ℤ) : dest.tape ((rear k).slot 4) z 0=answer.tape 4 z 0:=congrArg (fun c=>c.tape 4 z 0) link
  dsimp only
  refine ⟨t,by omega,fun z=>(congrArg (fun c=>c.tape ((rear k).slot 3) z 0) both).trans ((memAt z).trans (memory z)),
    (congrArg (fun c=>c.head ((rear k).slot 4)) both).trans (outHead.trans out),
    fun z=>(congrArg (fun c=>c.tape ((rear k).slot 4) z 0) both).trans ((outAt z).trans (bits z)),stop_⟩

end Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer.attached
