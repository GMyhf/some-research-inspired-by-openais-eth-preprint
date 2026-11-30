import Paper7.QuadraticVerifierPhysicalReplayAttached

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode CounterCode.Stmt.Emitter

theorem generated (F : Family k):∃C d : ℕ,∀(v : Fin k→ℕ) (N : ℕ),(∀i,v i≤N)→∃u,u≤C*(N+1)^d ∧
    (text (F.rows v)).length≤u ∧ (run F.producer (F.input v) u).head (Fin.last (k+F.recordPrinter.scratch))=(text (F.rows v)).length ∧
    (∀z j,(run F.producer (F.input v) u).tape (Fin.last (k+F.recordPrinter.scratch)) z (Fin.castSucc j)=Printer.symbol (source (F.rows v) z) j) ∧
    F.producer.table[code (read (run F.producer (F.input v) u))]=none:=by
  let P:=F.recordPrinter;let fee:Fee:=.add (.add .input P.fee) (.fixed 2)
  obtain ⟨C,d,poly⟩:=fee.polynomial
  refine ⟨C,d,?_⟩;intro v N bound
  obtain ⟨u,small,_,last,bytes,stop⟩:=ordinary P Printer.symbol StreamCode.empty StreamCode.physical_blank v N bound
  rw [F.record_file] at last bytes
  have reached:=(reach F.producer (F.input v) u (Fin.last (k+P.scratch))).2
  change (run F.producer (F.input v) u).head (Fin.last (k+P.scratch))≤0+(u:ℤ) at reached
  change (run F.producer (F.input v) u).head (Fin.last (k+P.scratch))=(text (F.rows v)).length at last
  rw [last] at reached
  exact ⟨u,small.trans (poly N),by omega,last,bytes,stop⟩

def Outcome (F : Family k) (v : Fin k→ℕ) (m : ℤ→Bool) (t width : ℕ) (answer : ℤ→Bool):Prop:=
  let device:=physical F.producer;let I:=boot (F.input v) m;let state:=run device I t
  Contained device I t width ∧ device.table.get (code (read state))=none ∧
  state.head ((rear (k+F.recordPrinter.scratch)).slot 1)=0 ∧
  ∀z,state.tape ((rear (k+F.recordPrinter.scratch)).slot 1) z 0=answer z

theorem uniform (F : Family k):∃C d : ℕ,∀(v : Fin k→ℕ) (N : ℕ),(∀i,v i≤N)→∀(p : ℕ) (m : ℤ→Bool),
    m 0=false→(∀j<p,iterateRows (F.rows v) m (j+1) 0=false)→iterateRows (F.rows v) m (p+1) 0=true→
    ∃t,t≤(p+2)*(C*(N+1)^d) ∧ Outcome F v m t (C*(N+1)^d) (iterateRows (F.rows v) m (p+1)):=by
  obtain ⟨K,d,printer⟩:=generated F
  refine ⟨10*(K+1),d,?_⟩;intro v N small p m init more stop
  obtain ⟨u,budget,len,ending,data,halt⟩:=printer v N small
  let rs:=F.rows v;let H:=(N+1)^d
  obtain ⟨t,cost,space,stopped,at0,bytes⟩:=attached F.producer (F.input v) rs m u p (fun _=>rfl) ending data halt init more stop
  have runLen:cycleCost rs≤3*u+2:=by have old:=time_bound rs;change (text rs).length≤u at len;unfold cycleCost;omega
  have pos:0<H:=pow_pos (by omega) _
  have total:8*u+5≤10*(K+1)*H:=by
    change u≤K*H at budget;rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega
  have per:3*(text rs).length+2≤3*u+2:=by change (text rs).length≤u at len;omega
  have time_:t≤(p+2)*(10*(K+1)*H):=by
    calc
      t≤u+1+(p+2)*(3*(text rs).length+2):=cost
      _≤(p+2)*(u+1)+(p+2)*(3*u+2):=Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_left _ per)
      _≤_:=by rw [←Nat.mul_add];apply Nat.mul_le_mul_left;omega
  refine ⟨t,time_,?_,stopped,at0,bytes⟩
  intro z hz i
  have h:=space z hz i
  change -((10*(K+1)*H:ℕ):ℤ)≤_ ∧ _≤((10*(K+1)*H:ℕ):ℤ)
  exact ⟨by omega,by omega⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.uniform

