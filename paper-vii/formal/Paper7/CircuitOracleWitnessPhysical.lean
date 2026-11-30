import Paper7.CircuitOracleWitnessAddressMachine
import Paper7.CircuitOracleWitnessEditorWalk
import Paper7.CircuitOracleWitnessTokenMask
import Paper7.CircuitOracleCompactCallMedia

namespace Paper7.CircuitLanguages.Relativized.WitnessMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Probes ReductionLanguages Gates Preparation

def parameter : Term 1:=.var 0
def printer:=FamilyFile.transducer (WitnessScript.family parameter) (WitnessScript.out parameter)
def port:Fin printer.k:=FamilyFile.output (WitnessScript.family parameter) (WitnessScript.out parameter)
def initialized (a : Exponent):=Preparation.call (first a) (addressPort a) printer
def source (a : Exponent):Fin (initialized a).k:=Preparation.slot (addressPort a) port

theorem authored (a : Exponent) (c : Circuit w):
    FamilyFile.original (WitnessScript.family parameter) (WitnessScript.out parameter) (Fields.word (WitnessSearch.address a.ticks c []))=WitnessWalk.input a.ticks c:=by
  let q:=WitnessSearch.address a.ticks c []
  let v:Fin 1→ℕ:=fun _=>q.length
  change FamilyFile.result (WitnessScript.family parameter) (WitnessScript.out parameter) v (Streaming.sym false (Fields.bits (Fields.word q)))=_
  rw [Fields.bits_word,WitnessScript.emitted a.ticks c [] parameter v rfl,WitnessTokens.mask_file];rfl

set_option maxHeartbeats 4000000 in
theorem staged (a : Exponent):∃C D : ℕ,∀{w : ℕ} (c : Circuit w),
    let x:=Fields.word (File.write c);let n:=WitnessPrice.scale a x.1 w;let M:=initialized a
    ∃t≤C*(n+1)^D,let S:=run M.machine (M.initial x) t
      M.stopped S ∧ S.head (source a)=0 ∧ S.tape (source a)=RawWriter.sourceCell (Fields.word (WitnessWalk.input a.ticks c)):=by
  obtain ⟨p,f,left⟩:=address_written a
  obtain ⟨k,b,right⟩:=FamilyFile.files (WitnessScript.family parameter) (WitnessScript.out parameter)
  let fee:=fun n : ℕ=>p*(n+1)^f+1+k*(queryBound n+1)^b
  have poly:PolyBound fee:=by
    let one:=PolyBound.constant 1
    exact (((PolyBound.constant p).mul ((PolyBound.identity.add one).pow f)).add one).add
      ((PolyBound.constant k).mul ((query_poly.add one).pow b))
  obtain ⟨C,D,cap⟩:=poly
  refine ⟨C,D,?_⟩;intro w c
  let x:=Fields.word (File.write c)
  let q:=Fields.word (WitnessSearch.address a.ticks c [])
  let n:=WitnessPrice.scale a x.1 w
  obtain ⟨t,ht,ready,home,cells⟩:=left c
  obtain ⟨u,hu,halt,rear,file⟩:=right q
  obtain ⟨τ,clock,stop,ports,_⟩:=Preparation.postcall (first a) printer (addressPort a) x q t u ready home
    (fun z h=>congrFun (congrFun cells z) h) halt
  have len:q.1≤queryBound n:=address_bound a c
  have price:u≤k*(queryBound n+1)^b:=hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) b))
  have budget:τ≤fee n:=by dsimp only [fee];change t≤p*(n+1)^f at ht;omega
  refine ⟨τ,budget.trans (cap n),stop,(ports port).1.trans rear,?_⟩
  funext z h
  have wrote:=file z h
  have actual:=congrArg (fun row=>RawWriter.sourceCell (Fields.word row) z h) (authored a c)
  exact (congrFun (congrFun (ports port).2 z) h).trans (wrote.trans actual)

def machine (a : Exponent):=Handoff.call (initialized a) (source a) WitnessEditor.machine
def result (a : Exponent):Fin ((initialized a).k+3):=Preparation.slot (source a) (2:Fin 3)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem searched (a : Exponent):∃K D F : ℕ,∀(r : Raw→Bool) {w : ℕ} (c : Circuit w),
    let x:=Fields.word (File.write c);let A:=(CircuitScheme.scheme a.ticks).oracle r;let M:=machine a
    ∃t≤K*(x.1+1)^D*2^(F*a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (result a)=0 ∧ S.tape (result a)=RawWriter.sourceCell (Fields.word (WitnessSearch.greedy a.ticks A c w)):=by
  obtain ⟨p,b,prepare⟩:=staged a
  let fee:=fun n : ℕ=>p*(n+1)^b+1+(8*queryBound n+n+4)
  have poly:PolyBound fee:=by
    let one:=PolyBound.constant 1
    exact (((PolyBound.constant p).mul ((PolyBound.identity.add one).pow b)).add one).add
      ((((PolyBound.constant 8).mul query_poly).add PolyBound.identity).add (PolyBound.constant 4))
  obtain ⟨C,D,cap⟩:=poly
  refine ⟨C*2^D,D,(a.denominator+1)*D,?_⟩;intro r w c
  let x:=Fields.word (File.write c)
  let y:=Fields.word (WitnessWalk.input a.ticks c)
  let n:=WitnessPrice.scale a x.1 w
  let A:=(CircuitScheme.scheme a.ticks).oracle r
  obtain ⟨t,ht,ready,home,cells⟩:=prepare c
  obtain ⟨u,hu,stop,out_,bytes⟩:=WitnessWalk.executed a.ticks A c
  obtain ⟨τ,cost,halt,ports,_⟩:=Handoff.media (initialized a) (source a) WitnessEditor.machine A x y t u ready home
    (fun z h=>congrFun (congrFun cells z) h) stop
  have q:WitnessWalk.addressSize a.ticks c≤queryBound n:=address_bound a c
  have width:w≤n:=(WitnessPrice.bounds ..).2.1
  have paid:τ≤fee n:=by dsimp only [fee];change t≤p*(n+1)^b at ht;omega
  exact ⟨τ,(paid.trans (cap n)).trans (WitnessPrice.charged a C D x.1 w),halt,(ports 2).1.trans out_,(ports 2).2.trans bytes⟩

theorem witness (a : Exponent):∃K D F : ℕ,∀(r : Raw→Bool) {w : ℕ} (c : Circuit w),
    let A:=(CircuitScheme.scheme a.ticks).oracle r;let M:=machine a;let x:=Fields.word (File.write c)
    (∃y,c.value A y=true)→∃t≤K*(x.1+1)^D*2^(F*a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (result a)=0 ∧ ∃y:Fin w→Bool,c.value A y=true ∧
        S.tape (result a)=RawWriter.sourceCell (Fields.word (List.ofFn y)):=by
  obtain ⟨K,D,F,run⟩:=searched a
  refine ⟨K,D,F,?_⟩;intro r w c
  dsimp only
  intro yes
  obtain ⟨τ,cap,stop,home,bytes⟩:=run r c
  obtain ⟨y,ok,eq⟩:=WitnessSearch.recovered a.ticks r c yes
  exact ⟨τ,cap,stop,home,y,ok,eq ▸ bytes⟩

end Paper7.CircuitLanguages.Relativized.WitnessMachine
#print axioms Paper7.CircuitLanguages.Relativized.WitnessMachine.witness
