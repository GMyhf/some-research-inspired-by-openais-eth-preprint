import Paper7.WordMultiTapeUnaryPrinterSource
import Paper7.CircuitLanguagePhysicalOutputs

/-! Reindex the fixed printer so its unary input sits on standard tape
zero. Each occupied data zero of the actual input supplies one length
mark, including the last. All other initial tape cells are blank. -/
namespace Paper7.DNNF.Explicit.CompactFile.Target
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
set_option maxRecDepth 4096

def exchange {K : ℕ} [NeZero K] (input : Fin K):Placement.Layout K K where
  slot:=Equiv.swap input 0
  lookup j:=some (Equiv.swap input 0 j)
  lookup_slot:=by intro i;simp
  slot_lookup:=by intro j i h;obtain rfl:=Option.some.inj h;simp
def channels (P : Printer (Option Bool) 1):=exchange (BinaryOutput.inputPort P)
def hardware (P : Printer (Option Bool) 1):=Placement.machine (channels P) (Placement.Layout.refl 2) (BinaryOutput.machine P)
def D (P : Printer (Option Bool) 1):Decider:=
  ⟨_,_,hardware P,(BinaryOutput.initial P (fun _=>0)).register,0⟩
def port (P : Printer (Option Bool) 1):Fin (D P).k:=(channels P).slot (BinaryOutput.outputPort P)
def file (N : ℕ):=Fields.word (List.replicate N false)
theorem cell (N:ℕ) (z:ℤ) (j:Fin 2):
    Relativized.RawWriter.sourceCell (file N) z j=if j=1 then UnaryLoader.bit N z else false:=by
  fin_cases j
  · simp [Relativized.RawWriter.sourceCell,file,Fields.word]
  · change (if z<0 then false else if z.toNat<(List.replicate N false).length then true else false)=_
    simp only [List.length_replicate,UnaryLoader.bit]
    by_cases neg:z<0
    · simp [neg,not_le.mpr neg]
    · have pos:=Int.not_lt.mp neg
      have eq:z.toNat<N↔z<(N:ℤ):=by omega
      simp [neg,pos,eq]
theorem restricted (P:Printer (Option Bool) 1) (N:ℕ):
    Placement.restrict (channels P) (Placement.Layout.refl 2) ((D P).initial (file N))=BinaryOutput.initial P (fun _=>N):=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨(BinaryOutput.fixed_initial P N).symm,?_,?_⟩
  · funext i;exact (BinaryOutput.zero_heads P _ i).symm
  · funext i z j
    calc
      ((D P).initial (file N)).tape ((channels P).slot i) z j=if ((channels P).slot i).val=0 then Relativized.RawWriter.sourceCell (file N) z j else false:=source_cells ..
      _=if i=BinaryOutput.inputPort P ∧ j=1 then UnaryLoader.bit N z else false:=?_
      _=(BinaryOutput.initial P (fun _=>N)).tape i z j:=(BinaryOutput.bare P N i z j).symm
    have hit:((channels P).slot i).val=0↔i=BinaryOutput.inputPort P:=by
      change ((Equiv.swap _ 0 i).val=0)↔_
      constructor
      · intro h;have eq:(Equiv.swap (BinaryOutput.inputPort P) 0) i=0:=Fin.ext h
        have back:=congrArg (Equiv.swap (BinaryOutput.inputPort P) 0) eq
        simpa only [Equiv.swap_apply_self,Equiv.swap_apply_right] using back
      · rintro rfl;rw [Equiv.swap_apply_left];rfl
    by_cases yes:i=BinaryOutput.inputPort P
    · rw [if_pos (hit.mpr yes),cell];simp only [yes,true_and]
    · rw [if_neg (fun h=>yes (hit.mp h)),if_neg (fun h=>yes h.1)]
theorem completed (P:Printer (Option Bool) 1):∃C e : ℕ,∀N xs,P.text (fun _=>N)=xs.map some→
    ∃t,t≤C*(N+1)^e ∧ let S:=WordSimulation.MultiTape.run (D P).machine ((D P).initial (file N)) t
      (D P).stopped S ∧ S.head (port P)=0 ∧ ∀z j,S.tape (port P) z j=Relativized.RawWriter.sourceCell (Fields.word xs) z j:=by
  obtain ⟨C,e,physical⟩:=BinaryOutput.uniform P
  refine ⟨C,e,?_⟩;intro N xs written
  obtain ⟨t,cap,halt,head,cells⟩:=physical (fun _=>N) N (fun _=>le_rfl) xs written
  let L:=channels P;let R:=Placement.Layout.refl 2
  let S:=WordSimulation.MultiTape.run (D P).machine ((D P).initial (file N)) t
  have sim:Placement.restrict L R S=WordSimulation.MultiTape.run (BinaryOutput.machine P) (BinaryOutput.initial P (fun _=>N)) t:=by
    rw [←restricted P N];exact Placement.run_exact ..
  refine ⟨t,cap,(Placement.stopped_exact L R _ S).mpr (sim ▸ halt),?_,?_⟩
  · exact (congrArg (fun s=>Config.head s (BinaryOutput.outputPort P)) sim).trans head
  · intro z j
    exact (congrArg (fun s=>Config.tape s (BinaryOutput.outputPort P) z j) sim).trans (cells z j)

end Paper7.DNNF.Explicit.CompactFile.Target
#print axioms Paper7.DNNF.Explicit.CompactFile.Target.completed
