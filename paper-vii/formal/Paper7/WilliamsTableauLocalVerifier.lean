import Paper7.WilliamsTableauLocalValidity

noncomputable section
namespace Paper7.WilliamsTableau
open WilliamsHierarchy WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files
theorem verifier_of_file {α:Type} {s:α→Word} {b:α→Bool} (file:Prints s (fun x=>[b x])):
    ∃V:ReductionLanguages.Verifier,∀x:α,Accepts V.decider (CircuitLanguages.Fields.word (s x))↔b x=true:=by
  obtain ⟨P,o,F,B,e,clock,legal⟩:=file
  let D:=call P o WilliamsHierarchy.Verifier.reader
  let ans:=fun x:Input=>(CircuitLanguages.Fields.bits (F x)).headD false
  have run_ (x:Input):∃t≤(B+2)*(x.1+1)^e,let C:=run D.machine (D.initial x) t
        D.stopped C ∧ C.register D.accept=ans x:=by
    obtain ⟨t,ht,stop,head,cells⟩:=clock x
    let y:=CircuitLanguages.Fields.bits (F x);have full:CircuitLanguages.Fields.word y=F x:=CircuitLanguages.Fields.word_bits _
    have at_ (i:ℤ) (b:Fin 2):(run P.machine (P.initial x) t).tape o i b=Relativized.RawWriter.sourceCell (CircuitLanguages.Fields.word y) i b:=full ▸ cells i b
    obtain ⟨u,hu,last_,bit⟩:=called P o WilliamsHierarchy.Verifier.reader x y t 1 stop head at_ (WilliamsHierarchy.Verifier.readout y).1
    have fit:1≤(x.1+1)^e:=Nat.one_le_pow _ _ (Nat.succ_pos _)
    change t≤B*(x.1+1)^e at ht
    exact ⟨u,hu.trans (by nlinarith only [ht,fit]),last_,bit.trans (WilliamsHierarchy.Verifier.readout y).2⟩
  let V:ReductionLanguages.Verifier:=⟨D,B+2,e,fun x=>by obtain ⟨t,cap,last_,_⟩:=run_ x;exact ⟨t,cap,last_⟩⟩
  refine ⟨V,?_⟩;intro x;let inp:=CircuitLanguages.Fields.word (s x)
  obtain ⟨t,_,halt,ans_⟩:=run_ inp
  have ret:(run D.machine (D.initial inp) t).register D.accept=b x:=by
    rw [ans_];change (CircuitLanguages.Fields.bits (F (CircuitLanguages.Fields.word (s x)))).headD false=_
    rw [legal x,CircuitLanguages.Fields.bits_word];rfl
  constructor
  · rintro ⟨u,done_,yes⟩;change (run D.machine (D.initial inp) u).register D.accept=true at yes
    rw [terminal_equal D _ u t done_ halt,ret] at yes;exact yes
  · intro yes;exact ⟨t,halt,ret.trans yes⟩

theorem local_verifier (p:Program):∃V:ReductionLanguages.Verifier,∀(I:Instance)(y:Fin (I.h+I.d)→Bool),
    Accepts V.decider (ReductionLanguages.pair (CircuitLanguages.Fields.word I.source) y) ↔ ¬Location.good p (I.atAddress y):=by
  have no_:=MainUniform.SparseLogic.not_ (Location.goodFile p)
  obtain ⟨V,file⟩:=verifier_of_file (NativeValueOracle.Capped.totalize no_)
  refine ⟨V,?_⟩;intro I y;let q:=I.atAddress y
  have src:CircuitLanguages.Fields.word q.file=ReductionLanguages.pair (CircuitLanguages.Fields.word I.source) y:=by
    unfold Location.file;rw [show q.args=y from I.address_bits y];exact ShortWitness.pair_data _ _
  rw [←src,file];exact MainUniform.SparseLogic.yes

theorem actual_circuit (p:Program):∃V:ReductionLanguages.Verifier,∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀I:Instance,
    let z:=CircuitLanguages.Fields.word I.source
    let w:=I.h+I.d
    let C:=CountCompiler.ExactWidth.instance_ V z w
    Decoder.At D o (CountCompiler.ExactWidth.request z w) (CircuitLanguages.Fields.word (ExplicitFile.word C)) (K*(z.1+w+2)^e) ∧
    (ExplicitFile.word C).length≤K*(z.1+w+2)^e ∧
    (∀y:Fin w→Bool,C.eval y=true↔¬Location.good p (I.atAddress y)) ∧
    ((¬∃y:Fin w→Bool,C.eval y=true)↔Valid (CircuitLanguages.Fields.word I.x) (I.history p)):=by
  obtain ⟨V,works⟩:=local_verifier p;obtain ⟨D,o,K,e,run_⟩:=CountCompiler.ExactWidth.compiled V
  refine ⟨V,D,o,K,e,?_⟩;intro I;dsimp only
  have val (y:Fin (I.h+I.d)→Bool): (CountCompiler.ExactWidth.instance_ V (CircuitLanguages.Fields.word I.source) (I.h+I.d)).eval y=true↔
      ¬Location.good p (I.atAddress y):=(CountCompiler.ExactWidth.truth ..).trans (works I y)
  have all:=I.all_addresses p
  refine ⟨(run_ (CircuitLanguages.Fields.word I.source) (I.h+I.d)).1,(run_ (CircuitLanguages.Fields.word I.source) (I.h+I.d)).2,val,?_⟩
  push_neg;apply Iff.trans _ all
  apply forall_congr';intro y;exact ((not_congr (val y)).trans not_not)
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.local_verifier
#print axioms Paper7.WilliamsTableau.actual_circuit
