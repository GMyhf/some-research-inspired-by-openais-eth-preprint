import Paper7.CircuitBlocksLocalOriginalFees
import Paper7.QuadraticVerifierPhysicalRelayCharges

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def termFee (c e:ℕ):Fee:=Relay.Charges.preprocessing c e
theorem fee_value (c e N:ℕ):(termFee c e).eval N=c*(N+1)^e:=by
  simp [termFee,Relay.Charges.preprocessing,Relay.Charges.power_eval,Relay.Charges.plus1,Relay.Charges.one,Fee.eval]
def allFees (A i K e:ℕ):Fee:=
  .add (.fixed 2) (.add (.mul (.fixed 2) (termFee A i)) (.add (.mul (.fixed 2) (termFee 64 6)) (termFee K e)))

theorem combined (A i K e N R p c u t s:ℕ) (positive:0<R) (print_:p≤A*(N+1)^i) (setup:c≤64*(N+1)^6)
    (field:s≤K*(N+1)^e) (run_:u≤R*s) (serial:t≤p+1+(c+1+u)):
    t≤R*((allFees A i K e).eval N) ∧ p+1+(p+(c+1+(c+s)))≤(allFees A i K e).eval N:=by
  let a:=A*(N+1)^i;let b:=64*(N+1)^6;let d:=K*(N+1)^e
  have spec:(allFees A i K e).eval N=2+(2*a+(2*b+d)):=by simp only [allFees,Fee.eval,fee_value];rfl
  have start:p+1+(c+1)≤a+b+2:=by change p≤a at print_;change c≤b at setup;omega
  have first:a+b+2≤R*(a+b+2):=Nat.le_mul_of_pos_left _ positive
  have last:u≤R*d:=run_.trans (Nat.mul_le_mul_left _ field)
  have bound:t≤R*(a+b+2)+R*d:=by omega
  rw [←Nat.mul_add] at bound;rw [spec]
  exact ⟨bound.trans (Nat.mul_le_mul_left _ (by omega)),by change p≤a at print_;change c≤b at setup;change s≤d at field;omega⟩

noncomputable def printedValue (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool):List Bool:=
  Walsh.Exported.word (BitStream.low (w+1) (localCount O p o j (fun q=>Y (portOrder O p j q))).toNat [])

def Written (D:Decider) (a:Fin D.k) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (t width:ℕ):Prop:=
  let input_:=Fields.word (bareQuery O p j o Y);let L:=w+1
  Relay.Loader.Answer (Relay.Chain.machine engine2 D.machine a) (Relay.Chain.boot engine2 a (D.initial input_))
    (Relay.Chain.output engine2 D.k) 0 t width 1 (L+1+L) (printedValue O p j o Y)

theorem from_raw:∃D:Decider,∃a:Fin D.k,∃A d:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),
    b≤w+g→let W:=A*((bareQuery O p j o Y).length+1)^d
    ∃t,t≤2^hidden O p j*W ∧ Written D a O p j o Y t W:=by
  obtain ⟨D,a,f,A,i,prepare,bytes⟩:=original_printer
  obtain ⟨K,e,core⟩:=replayed
  obtain ⟨C,d,power⟩:=(allFees A i K e).polynomial
  refine ⟨D,a,C,d,?_⟩;intro w g b O p j o Y labels
  let Q:=query O p j o Y;let B:=Q.length+1;let L:=w+1;let h:=hidden O p j
  let N:=(bareQuery O p j o Y).length;let x:=Fields.word (bareQuery O p j o Y);let es:=events O p j o Y
  let s:=K*B^e;let v:=knobs w g b (Code.width w g) j.val h;let c:=PackedReplay.code B 6 v
  let ans:=printedValue O p j o Y
  obtain ⟨p0,maxT,stop,at0,bits⟩:=prepare x
  have file:∀z l,(run D.machine (D.initial x) p0).tape a z l=Relativized.RawWriter.sourceCell (Fields.word (Relay.binary es)) z l:=by
    intro z l;exact (bits z l).trans (congrArg (fun I=>Relativized.RawWriter.sourceCell I z l) (bytes O p j o Y labels))
  obtain ⟨u,time,body⟩:=core O p j o Y labels
  obtain ⟨inputs,data_⟩:=requested B c (seed w Q)
  have amt:(localCount O p o j (fun q=>Y (portOrder O p j q))).toNat=tally O p j o Y (2^h):=by
    have a:=congrArg Int.toNat (entry_count O p j o Y);exact a.symm
  have counted:Walsh.Stream.CountRun engine2 (Relay.Loader.requested es) (memory (Relay.payload es)) u s 1 (L+1+L) ans:=by
    change Walsh.Stream.CountRun engine2 (Relay.Loader.requested (request B c (seed w Q))) (memory (Relay.payload (request B c (seed w Q)))) _ _ _ _ _
    rw [inputs,data_];unfold ans printedValue;rw [amt];exact body
  obtain ⟨t,joined,result⟩:=Relay.Chain.physical engine2 D.machine (D.initial x) a es p0 u s 1 (L+1+L) ans (fun _=>rfl) stop at0 file counted
  have qle:Q.length≤N:=by change _≤(Fields.unary b++Q).length;rw [List.length_append];omega
  have pre:p0≤A*(N+1)^i:=maxT
  have relay:Relay.Loader.cost es≤64*(N+1)^6:=(relay_fee O p j o Y labels).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : Q.length+1≤N+1) 6))
  have ram:s≤K*(N+1)^e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [B];omega) e)
  obtain ⟨budget,space⟩:=combined A i K e N (2^h) p0 (Relay.Loader.cost es) u t s (pow_pos (by decide) _) pre relay ram time joined
  exact ⟨t,budget.trans (Nat.mul_le_mul_left _ (power N)),Relay.wider _ _ _ _ _ _ _ _ _ _ (space.trans (power N)) result⟩

theorem original_entry:∃D:Decider,∃a:Fin D.k,∃C d:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),
    b≤w+g→let S:=(Code.write (circuit p o)).length;let I:=interfaces O p
    let W:=C*(S+w+I+1)^d
    ∃t,t≤2^hidden O p j*W ∧ Written D a O p j o Y t W:=by
  obtain ⟨D,a,A,e,raw⟩:=from_raw
  refine ⟨D,a,A*16^e,2*e,?_⟩;intro w g b O p j o Y labels
  let S:=(Code.write (circuit p o)).length;let I:=interfaces O p;let n:=S+w+I+1;let N:=(bareQuery O p j o Y).length
  have size:N+1≤16*n^2:=query_size O p j o Y labels
  have poly:A*(N+1)^e≤(A*16^e)*n^(2*e):=by
    calc
      _≤A*(16*n^2)^e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size e)
      _=_:=by rw [mul_pow,←pow_mul,Nat.mul_assoc]
  obtain ⟨t,clock,out⟩:=raw O p j o Y labels
  exact ⟨t,clock.trans (Nat.mul_le_mul_left _ poly),Relay.wider _ _ _ _ _ _ _ _ _ _ poly out⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.original_entry

