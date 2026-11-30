import Paper7.DNNFExplicitCompactLoad
import Paper7.DNNFExplicitCompactTarget

/-! Feed the actually decoded binary natural to an arbitrary fixed
length-parameter printer. The ordinary stages share their rewound file
and charge the binary expansion as well as every output symbol. -/
namespace Paper7.DNNF.Explicit.CompactFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def binaryPrinter (P : Printer (Option Bool) 1):=call Load.loader Load.port (Target.D P)
def outputPort (P : Printer (Option Bool) 1):Fin (binaryPrinter P).k:=slot Load.port (Target.port P)
def Generates (D : Decider) (out : Fin D.k) (f:ℕ→List Bool):Prop:=
  ∃C e : ℕ,∀N:ℕ,∃t,t≤C*(N+1)^e ∧ let S:=WordSimulation.MultiTape.run D.machine (D.initial (Load.source N)) t
    D.stopped S ∧ S.head out=0 ∧ ∀z j,S.tape out z j=Relativized.RawWriter.sourceCell (Fields.word (f N)) z j

theorem binary (P : Printer (Option Bool) 1) (f:ℕ→List Bool) (spec:∀N,P.text (fun _=>N)=(f N).map some):
    Generates (binaryPrinter P) (outputPort P) f:=by
  obtain ⟨C,e,emit⟩:=Target.completed P
  refine ⟨32+1+C,2+e,?_⟩;intro N
  obtain ⟨u,hu,halt,home,raw⟩:=Load.prepared N
  obtain ⟨v,hv,done,output,printed⟩:=emit N (f N) (spec N)
  obtain ⟨t,cap,stop,view,_⟩:=postcall Load.loader (Target.D P) Load.port (Load.source N)
      (Load.unaryFile N) u v halt home raw done
  obtain ⟨head,tape⟩:=view (Target.port P)
  have a:(N+1)^2≤(N+1)^(2+e):=Nat.pow_le_pow_right (by omega) (by omega)
  have b:(N+1)^e≤(N+1)^(2+e):=Nat.pow_le_pow_right (by omega) (by omega)
  have ucap:=Nat.mul_le_mul_left 32 a
  have vcap:=Nat.mul_le_mul_left C b
  have pos:0<(N+1)^(2+e):=pow_pos (by omega) _
  refine ⟨t,by rw [Nat.add_mul];omega,stop,head.trans output,?_⟩
  intro z j;exact (congrFun (congrFun tape z) j).trans (printed z j)

end Paper7.DNNF.Explicit.CompactFile
#print axioms Paper7.DNNF.Explicit.CompactFile.binary
