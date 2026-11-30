import Paper7.CircuitLanguageDecoderOptional

/-! A partial decoder's invalid descriptions reject even when the
original language contains every binary string. The validity test
is itself a finite transition table on the real data track. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder.Optional
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

def status (x : Input) := RawWriter.sourceCell x 0 0
def instruction (v : Query 2 1 2→Bool) : Action 2 1 2 :=
  ⟨fun i=>if i=0 then true else v (.inr (0,0)),fun i j=>v (.inr (i,j)),fun _=>1⟩
def table (v : Query 2 1 2→Bool) : Option (Action 2 1 2) :=
  if v (.inl 0) then none else some (instruction v)
def bitMachine : Decider:=⟨2,1,⟨Vector.ofFn (fun j=>table (decodeKey j))⟩,fun _=>false,1⟩

theorem fetched (C : Config 2 1 2) : bitMachine.machine.table[WordSimulation.MultiTape.code (read C)]=table (read C) := by
  change (Vector.ofFn _)[(WordSimulation.MultiTape.code (read C)).val]=_
  rw [Vector.getElem_ofFn]
  exact congrArg table (decode_code (read C))
theorem bit_run (x : Input) : let D:=bitMachine
    let C:=run D.machine (D.initial x) 1
    D.stopped C ∧ C.register D.accept=status x := by
  let S:=bitMachine.initial x
  have begin_ : table (read S)=some (instruction (read S)):=rfl
  have path : run bitMachine.machine S 1=applyAction (instruction (read S)) S := by
    change applyAction ((bitMachine.machine.table[WordSimulation.MultiTape.code (read S)]).getD _) S=_
    rw [show bitMachine.machine.table[WordSimulation.MultiTape.code (read S)]=some (instruction (read S)) from (fetched S).trans begin_]
    rfl
  change bitMachine.stopped (run bitMachine.machine S 1) ∧ (run bitMachine.machine S 1).register bitMachine.accept=_
  rw [path]
  refine ⟨?_,?_⟩
  · change bitMachine.machine.table[WordSimulation.MultiTape.code (read _)]=none
    exact (fetched (applyAction (instruction (read S)) S)).trans rfl
  · change (S.tape (0:Fin 1) 0 0)=status x
    exact (source_cells bitMachine x (0:Fin 1) 0 0).trans (if_pos rfl)

def detector := call project (port 1) bitMachine
def validator := call (warm Normalizer.program) (port 1) detector

theorem check (x : Input) (q y : Word) (eq : Normalizer.norm (Fields.bits x)=Tagged.pairWord q y) :
    ∃t≤25*(x.1+1),let C:=run validator.machine (validator.initial x) t
      validator.stopped C ∧ C.register validator.accept=status (Fields.word q) := by
  obtain ⟨s,p,source⟩:=Normalizer.printed x (fun _=>false)
  obtain ⟨t,lt,ready,head,file⟩:=warmed p
  have len : (Normalizer.norm (Fields.bits x)).length=2*x.1+1:=by simp [Normalizer.norm,Fields.bits];omega
  rw [source,len] at lt
  rw [source,eq] at file
  have rawlen:=congrArg List.length eq
  rw [len] at rawlen
  simp only [Tagged.pairWord,Fields.unary,List.length_append,List.length_replicate,List.length_singleton] at rawlen
  obtain ⟨u,lu,ok,origin,bytes⟩:=projected q y
  obtain ⟨stop,bit⟩:=bit_run (Fields.word q)
  obtain ⟨v,lv,done,answer⟩:=called project (port 1) bitMachine (Fields.word (Tagged.pairWord q y)) q u 1 ok origin bytes stop
  obtain ⟨z,lz,halt,value⟩:=called (warm Normalizer.program) (port 1) detector x (Tagged.pairWord q y) t v ready head file done
  exact ⟨z,by omega,halt,value.trans (answer.trans bit)⟩

theorem bitNP : NP (fun x=>status x=true) := by
  have hi : HaltsWithin validator (fun n=>25*(n+1)^1) := by
    intro x;obtain ⟨q,y,eq⟩:=Normalizer.typed (Fields.bits x)
    obtain ⟨t,le,done,_⟩:=check x q y eq
    exact ⟨t,by simpa only [pow_one] using le,done⟩
  refine ⟨⟨validator,25,1,hi⟩,0,0,?_⟩
  intro x
  have valid (v : Fin (0*(x.1+1)^0)→Bool) : Accepts validator (pair x v)↔status x=true := by
    let q:=Fields.bits x
    let y:=List.ofFn v
    let pad:=List.replicate ((Tagged.pairWord q y).length+1) false
    have eq : Normalizer.norm (Fields.bits (pair x v))=Tagged.pairWord q (y++pad):=by
      rw [ShortWitness.original_pair];exact Normalizer.pair q y
    obtain ⟨t,_,stop,ans⟩:=check (pair x v) q (y++pad) eq
    rw [show Fields.word q=x from Fields.word_bits x] at ans
    constructor
    · rintro ⟨u,done,ok⟩;rw [terminal_equal validator _ u t done stop,ans] at ok;exact ok
    · exact fun yes=>⟨t,stop,ans.trans yes⟩
  exact ⟨fun yes=>⟨fun _=>false,(valid _).mpr yes⟩,fun ⟨v,yes⟩=>(valid v).mp yes⟩

def language (R : Reader) (L : Language) (q : Input) := ∃z,R.value q=some z ∧ L z
theorem validNP (R : Reader) (L : Language) (mem : NP L) : NP (language R L) := by
  by_cases no : ∃z,¬L z
  · obtain ⟨fallback,bad⟩:=no
    obtain ⟨U,eq⟩:=extension R fallback
    have same : (fun x=>L (U.value x))=language R L := by
      funext x;apply propext
      rw [eq]
      unfold language
      cases h:R.value x <;> simp [bad]
    exact same ▸ Decoder.complete U L mem
  · have all (z : Input) : L z:=by by_contra h;exact no ⟨z,h⟩
    let U : Decoder.Reader:=⟨R.device,R.port,fun x=>coded (R.value x),R.coeff,R.degree,R.reads⟩
    have same : (fun x=>status (U.value x)=true)=language R L := by
      funext x;apply propext
      change (status (coded (R.value x))=true)↔∃z,R.value x=some z ∧ L z
      cases h:R.value x with
      | none=>simp [coded,status,RawWriter.sourceCell,Fields.word]
      | some z=>simp [coded,status,RawWriter.sourceCell,Fields.word,all]
    exact same ▸ Decoder.complete U _ bitNP
end Paper7.CircuitLanguages.Preparation.Decoder.Optional
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.Optional.validNP
