import Paper7.NormalBarrierModulusPhysicalCounter
import Paper7.NativeDfsReplayFile
import Paper7.BackdoorPhysicalOrdinaryReturn
import Paper7.NativeDfsFileCallback

/-! A single original-file machine tests one monic candidate. Every trial
uses the same physical workspace; the half-degree counter appears only in
the multiplicative time. The case h=0 executes one genuine terminating
round and returns no factor. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Counter
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def data (p:Row N):=memory ([false,false]++RawTape.bits p)
def orbit (p:Row N) (H:ℕ):=RankReduction.Physical.Walsh.Replay.iterateRows (step.rows (vars N H)) (data p)
def input (p:Row N) (H:ℕ):=RawFamily.binarySource (by decide:2≤252) (vars N H) (RawTape.bits p)
theorem initial (p:Row N) (H:ℕ):Frame p H 0 (data p):=by
  refine ⟨?_,?_,?_⟩
  · intro i;exact (suffix_memory [false,false] (RawTape.bits p) i.val).trans (Trial.bits_at ..)
  · intro i;rw [Nat.zero_testBit];apply memory_blank _ _ (Or.inr ?_)
    have len:([false,false]++RawTape.bits p).length=2+N:=by rw [List.length_append,RawTape.bits_length];rfl
    rw [len];exact_mod_cast Nat.le_add_right (2+N) i.val
  · rfl
theorem reached (p:Row N) (H j:ℕ) (before:j≤2^H):Frame p H j (orbit p H j):=by
  induction j with
  | zero=>exact initial p H
  | succ j ih=>exact (advanced p H j (orbit p H j) (ih (by omega)) before).1
theorem last_ (p:Row N) (H j:ℕ) (lt:j<2^H):(orbit p H (j+1)) 0=decide (j+1=2^H):=
  (advanced p H j (orbit p H j) (reached p H j lt.le) lt).2

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀{N} (p:Row N) (H:ℕ),
    let x:=input p H;let P:=K*(x.1+1)^e
    ∃u≤2^H*P,FileCall.Returns D o x (Fields.word [across p H (2^H)]) u P:=by
  obtain ⟨F,a,A,e,body⟩:=NativeDfsReplayExport.standard (by decide:2≤252) [false,false] step n (.constant 1) (.constant 1)
  let E:=NativeDfsReplayExport.engine step (.constant 1) (.constant 1)
  refine ⟨BackdoorCount.LeafPorts.binary E F a,BackdoorCount.LeafPorts.output E F a,2*A,e,?_⟩
  intro N p H
  let x:=input p H;let count:=2^H;let space:=A*(x.1+1)^e
  have pos:0<count:=by change 0<(2:ℕ)^H; positivity
  have eq:count-1+1=count:=by omega
  have more (j:ℕ) (lt:j<count-1):orbit p H (j+1) 0=false:=by
    rw [last_ p H j (by change j<count;omega)];exact decide_eq_false (by change ¬j+1=count;omega)
  have halt:orbit p H (count-1+1) 0=true:=by
    rw [last_ p H _ (by change count-1<count;omega)];exact decide_eq_true eq
  obtain ⟨t,clock,returned⟩:=body (vars N H) (RawTape.bits p) (count-1) (RawTape.bits_length _) rfl more halt
  change NativeDfsReplayExport.Saved step (.constant 1) (.constant 1) F a x t space (view (orbit p H (count-1+1)) 1 1) at returned
  have value_:view (orbit p H (count-1+1)) 1 1=[across p H count]:=by
    rw [eq];change [orbit p H count 1]=_;rw [(reached p H count le_rfl).reject]
  rw [value_] at returned
  have real_:=BackdoorCount.LeafPorts.converted E F a x t space [across p H count] returned
  have widen:2*space=(2*A)*(x.1+1)^e:=(Nat.mul_assoc ..).symm
  have pay:t≤count*(2*space):=clock.trans ((Nat.mul_le_mul_right space (by omega:count-1+2≤count*2)).trans_eq (Nat.mul_assoc ..))
  rw [widen] at pay
  exact ⟨t,pay,Files.space_mono real_ ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_eq widen)⟩

theorem irreducibility_file:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀(N:ℕ) (p:Row (N+1)),
    let H:=(N+1)/2;let x:=input p H;let P:=K*(x.1+1)^e
    ∃b:Bool,(b=false ↔ Irreducible (divisor p)) ∧ ∃u≤2^H*P,FileCall.Returns D o x (Fields.word [b]) u P:=by
  obtain ⟨D,o,K,e,go⟩:=ordinary
  exact ⟨D,o,K,e,fun N p=>⟨_,none_iff p (Nat.zero_lt_succ N),go p ((N+1)/2)⟩⟩

end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Counter
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Counter.ordinary
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Counter.irreducibility_file

