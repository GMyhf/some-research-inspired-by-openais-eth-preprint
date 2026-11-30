import Paper7.CircuitOracleCircuitRuntime
import Paper7.CircuitLanguagePreparedTape

namespace Paper7.CircuitLanguages.Relativized.WitnessAddressFile
open Preparation Counter Counter.CountBank Counter.CircuitPad Counter.CircuitScan Probes Gates WordSimulation.MultiTape

def device (a : Exponent):=warm (body a none)
def port_ (a : Exponent):Fin (device a).k:=Counter.port 14
def address_ (e : ℕ→ℕ) (c : Circuit w):=derived (CircuitScheme.pad e) (CircuitScheme.Item.word ⟨w,c,none⟩)

theorem number (e : ℕ→ℕ) (c : Circuit w) (norm:w≤(File.write c).length):
    (address_ e c).length=((File.write c).length+3)^2*2^(e w):=by
  let i:CircuitScheme.Item:=⟨w,c,none⟩
  have width_:CircuitScheme.width i.word=w:=by simp [CircuitScheme.width,CircuitScheme.load_item i norm,i]
  have bytes_:i.word=false::File.write c:=rfl
  change (derived (CircuitScheme.pad e) i.word).length=_
  rw [derived_size _ _ (CircuitScheme.room ..),CircuitScheme.pad,width_,bytes_,List.length_cons]

set_option maxHeartbeats 1200000 in
theorem printed (a : Exponent) (c : Circuit w) (norm:w≤(File.write c).length):
    let x:=Fields.word (File.write c);let q:=address_ a.ticks c
    ∃t≤runtime a x.1 (CircuitEncoding.Code.width w c.gates) w 1+q.length+4,
      let S:=run (device a).machine ((device a).initial x) t
      (device a).stopped S ∧ S.head (port_ a)=0 ∧ S.tape (port_ a)=RawWriter.sourceCell (Fields.word q):=by
  let I:CircuitScheme.Item:=⟨w,c,none⟩
  let raw_:=File.write c
  let x:=Fields.word raw_
  let s:=raw_.length
  let A:Word→Bool:=fun _=>false
  let part:=tag none
  have dimensions_:=dimensions c A
  have written:=prefix_run part raw_ w A
  have prepared_:=CounterLayout.run (run_join dimensions_ written) room (fun _=>0)
  have init:CounterLayout.data room (fun _=>0) (Data.empty : Data 13)=Data.empty:=by
    change (⟨0,_,[]⟩:Data 14)=⟨0,_,[]⟩;congr 1;funext i;fin_cases i <;>rfl
  rw [init] at prepared_
  obtain ⟨u,hu,z,arithmetic,bytes⟩:=calculated a s w part.length (prepared part raw_)
  have complete:=run_join prepared_ (run_more (run_arith x A s arithmetic) hu)
  obtain ⟨t,ht,stop,home,cells⟩:=warmed complete
  have real_:CircuitScheme.width I.word=w:=by simp [CircuitScheme.width,CircuitScheme.load_item I norm,I]
  have addr:z.out=address_ a.ticks c:=by
    change z.out=derived (CircuitScheme.pad a.ticks) I.word
    rw [bytes,derived,CircuitScheme.pad,real_,payload]
    simp only [CircuitScan.prepared,part,raw_,CircuitPad.count,s,List.length_append,Nat.add_comm (tag none).length]
    rfl
  change t≤readFee s (CircuitEncoding.Code.width w c.gates) w+1+prefixFee s part.length+1+charge a s w part.length+z.out.length+4 at ht
  rw [addr] at ht
  refine ⟨t,?_,stop,home,?_⟩
  · dsimp only [runtime];change t≤readFee s _ w+1+prefixFee s 1+1+charge a s w 1+3+_+4
    change t≤readFee s _ w+1+prefixFee s 1+1+charge a s w 1+_+4 at ht
    omega
  · funext p j
    have bit:=cells p j
    change _=RawWriter.sourceCell (Fields.word z.out) p j at bit
    rwa [addr] at bit

end Paper7.CircuitLanguages.Relativized.WitnessAddressFile
#print axioms Paper7.CircuitLanguages.Relativized.WitnessAddressFile.printed
