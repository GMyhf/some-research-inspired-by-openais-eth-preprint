import Paper7.NativeDfsFileAlgebra
import Paper7.CircuitLanguageDecoderValidity
import Paper7.CircuitLanguageCountReduction

/-! Certificate checking on the canonical caller files gives coNP in the
ordinary paired-input multitape definition. The lower-bound interface
requires an actual polynomial-time transducer for each language. -/
noncomputable section
namespace Paper7.NativeRecognition
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl.Files
attribute [local irreducible] Prints

def CoNP (L : Language) : Prop := NP (fun x=>¬L x)

def Upper {α : Type} (file : α→Word) (good : α→Prop) : Prop :=
  ∃L : Language,CoNP L ∧ ∀a,L (Fields.word (file a)) ↔ good a

def Hard {α : Type} (file : α→Word) (good : α→Prop) : Prop :=
  ∀L : Language,CoNP L → ∃make : Input→α,
    Prints Fields.bits (file ∘ make) ∧ ∀x,L x ↔ good (make x)

def Witness {α : Type} (file : α→Word) (c d : ℕ) :=
  (a : α) × (Fin (c*((file a).length+1)^d)→Bool)

def witnessFile {α : Type} (file : α→Word) {c d : ℕ} (v : Witness file c d) : Word :=
  NativeDfsControl.Files.pair (file v.1) (List.ofFn v.2)

theorem physical_verifier {α : Type} {source : α→Word} {verdict : α→Bool}
    (check : Prints source (fun a=>[verdict a])) :
    ∃V : Verifier,∀a,Accepts V.decider (Fields.word (source a)) ↔ verdict a=true := by
  unfold Prints at check
  obtain ⟨D,o,f,A,d,clock,file⟩ := check
  let K : Language := fun x=>Decoder.Optional.status x=true
  have readbit : DecidesWithin Decoder.Optional.bitMachine K (fun _=>1) := by
    intro x
    obtain ⟨stop,answer⟩ := Decoder.Optional.bit_run x
    exact ⟨1,le_rfl,stop,(congrArg (·=true) answer).to_iff⟩
  have run_ := preimage (L:=fun _=>1) clock readbit (fun _=>le_rfl)
  let M := call D o Decoder.Optional.bitMachine
  have cap (b : ℕ) : A*(b+1)^d+1+1 ≤ (A+2)*(b+1)^d := by
    have z : 1≤(b+1)^d := Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul];omega
  have halt : HaltsWithin M (fun b => (A+2)*(b+1)^d) := by
    intro x
    obtain ⟨t,ht,stop,_⟩ := run_ x
    exact ⟨t,ht.trans (cap _),stop⟩
  refine ⟨⟨M,A+2,d,halt⟩,?_⟩
  intro a
  let x := Fields.word (source a)
  obtain ⟨t,_,done,correct⟩ := run_ x
  have last : K (f x) ↔ verdict a=true := by
    change Decoder.Optional.status (f (Fields.word (source a)))=true ↔ _
    rw [file]
    simp [Decoder.Optional.status,CircuitLanguages.Relativized.RawWriter.sourceCell,Fields.word]
  have ans := correct.trans last
  constructor
  · rintro ⟨u,stop,yes⟩
    exact ans.mp (terminal_equal M (M.initial x) u t stop done ▸ yes)
  · intro yes
    exact ⟨t,done,ans.mpr yes⟩

theorem certificates {α : Type} {file : α→Word} {good : α→Prop}
    (c d : ℕ) (test : Witness file c d→Bool)
    (machine : Prints (witnessFile file) (fun v=>[test v]))
    (bad : ∀a,¬good a ↔ ∃y,test ⟨a,y⟩=true) : Upper file good := by
  classical
  obtain ⟨V,works⟩ := physical_verifier machine
  let Yes (x : Input) := ∃y : Fin (c*(x.1+1)^d)→Bool,Accepts V.decider (ReductionLanguages.pair x y)
  refine ⟨fun x=>¬Yes x,⟨V,c,d,fun x=>Classical.not_not⟩,?_⟩
  intro a
  apply not_iff_not.mp
  change ¬¬ Yes (Fields.word (file a)) ↔ ¬good a
  rw [Classical.not_not,bad]
  apply exists_congr
  intro y
  have same := works (⟨a,y⟩ : Witness file c d)
  simpa only [witnessFile,ShortWitness.pair_data] using same

def unsat (D : NativeBoolean.Description) : Prop :=
  ∀y,CountCompiler.BooleanDAG.eval D.inputs D.body y=false

def CircuitFile (D : NativeBoolean.Description) := Fields.bits (NativeBoolean.BinaryCode.query D)

theorem unsat_hard {α : Type} (file : α→Word) (good : α→Prop) (make : NativeBoolean.Description→α)
    (compiler : Prints CircuitFile (file ∘ make))
    (exact_ : ∀D : NativeBoolean.Description,D.precision=1→
      NativeBoolean.Valid (NativeBoolean.Evaluation.base D.inputs) D.body→
      (good (make D) ↔ unsat D)) : Hard file good := by
  classical
  rintro L ⟨V,c,d,sat⟩
  let C := CountCompiler.circuit V c d
  obtain ⟨M,o,A,e,clock,_⟩ := CountCompiler.physical V c d
  have first : Prints Fields.bits (CircuitFile ∘ C) := by
    unfold Prints
    exact ⟨M,o,_,A,e,clock,fun x=>by simp only [Function.comp_apply,CircuitFile,Fields.word_bits,C]⟩
  refine ⟨make ∘ C,first.then_ (compiler.reindex C),?_⟩
  intro x
  obtain ⟨_,one,_,valid,wh,_⟩ := CountCompiler.exact V c d x
  change L x ↔ good (make (C x))
  rw [exact_ (C x) one valid]
  constructor
  · intro hx y
    cases h : CountCompiler.BooleanDAG.eval (C x).inputs (C x).body y with
    | false=>rfl
    | true=>exact False.elim ((sat x).mpr ⟨y,(wh y).mp h⟩ hx)
  · intro empty
    by_contra non
    obtain ⟨y,accept⟩ := (sat x).mp non
    have bit := (wh y).mpr accept
    exact Bool.noConfusion ((empty y).symm.trans bit)

end Paper7.NativeRecognition
