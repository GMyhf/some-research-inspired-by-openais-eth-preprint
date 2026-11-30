import Paper7.CircuitRaceConfiguration

/-! The race starts with the original input files and blank work tapes.
Both the initialized configuration file and its relation to the ordinary
machine's actual initial configuration are constructed here. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl.Files WordSimulation.MultiTape CircuitLanguages
open CircuitLanguages.Preparation ReductionLanguages

def Tape.fromList (xs:List Cell):Tape := ⟨[],xs.headD blank,xs.tail⟩
def Tape.empty:Tape := ⟨[],blank,[]⟩
def marked (x:Word):List Cell := x.map (fun b=>(true,b))++[blank]
def Tape.load (x:Word):Tape := Tape.fromList (marked x)
def Configuration.initial (D:Decider) (x:Word):Configuration D.q D.k :=
  ⟨D.control,fun i=>if i.val=0 then Tape.load x else Tape.empty⟩

theorem Tape.fromList_nat (xs:List Cell) (n:ℕ):(Tape.fromList xs).at n=xs.getD n blank:=by
  cases n with
  | zero=>exact (get_zero xs).symm
  | succ n=>exact get_tail xs n

theorem appended_blank (xs:List Cell) (n:ℕ):(xs++[blank]).getD n blank=xs.getD n blank:=by
  induction xs generalizing n with
  | nil=>cases n <;>rfl
  | cons a xs ih=>cases n with
    | zero=>rfl
    | succ n=>exact ih n

theorem marked_cell (x:Word) (n:ℕ) (b:Fin 2):
    glyph ((marked x).getD n blank) b=Relativized.RawWriter.sourceCell (Fields.word x) n b:=by
  rw [marked,appended_blank]
  by_cases hn:n<x.length
  · have h:x[n]?=some x[n]:=List.getElem?_eq_getElem hn
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,h,Option.map_some,Option.getD_some]
    fin_cases b <;>simp [Relativized.RawWriter.sourceCell,Fields.word,hn,glyph]
  · have h:x[n]?=none:=List.getElem?_eq_none (by omega)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,h,Option.map_none,Option.getD_none]
    fin_cases b <;>simp [Relativized.RawWriter.sourceCell,Fields.word,hn,glyph,blank]

theorem Tape.load_cell (x:Word) (z:ℤ) (b:Fin 2):
    glyph ((Tape.load x).at z) b=Relativized.RawWriter.sourceCell (Fields.word x) z b:=by
  cases z with
  | ofNat n=>
    change glyph ((Tape.fromList (marked x)).at (n:ℤ)) b=_
    rw [Tape.fromList_nat];exact marked_cell x n b
  | negSucc n=>fin_cases b <;>simp [Tape.load,Tape.fromList,Tape.at,glyph,blank,Relativized.RawWriter.sourceCell]

theorem Tape.empty_cell (z:ℤ) (b:Fin 2):glyph (Tape.empty.at z) b=false:=by
  cases z with
  | ofNat n=>cases n <;>fin_cases b <;>rfl
  | negSucc n=>fin_cases b <;>rfl

theorem ordinary_initial_tape (D:Decider) (x:Word) (i:Fin D.k) (z:ℤ) (b:Fin 2):
    (D.initial (Fields.word x)).tape i z b=if i.val=0 then Relativized.RawWriter.sourceCell (Fields.word x) z b else false:=by
  simp only [Decider.initial,WordSimulation.MultiTape.initial,initialCell,Decider.inputStart,seedValue,Relativized.RawWriter.sourceCell]
  split_ifs <;>rfl

theorem Configuration.initial_represents (D:Decider) (x:Word):
    Represents (D.initial (Fields.word x)) (Configuration.initial D x):=by
  refine ⟨rfl,?_⟩;intro i z b
  change (D.initial (Fields.word x)).tape i (0+z) b=_
  rw [zero_add,ordinary_initial_tape]
  by_cases h:i.val=0
  · simpa only [Configuration.initial,if_pos h] using (Tape.load_cell x z b).symm
  · simpa only [Configuration.initial,if_neg h] using (Tape.empty_cell z b).symm

theorem marked_nonempty (x:Word):marked x≠[]:=by
  intro h;have len:=congrArg List.length h
  simp only [marked,List.length_append,List.length_map,List.length_cons,List.length_nil] at len
  omega

theorem Tape.load_file (x:Word):(Tape.load x).file=pair [] ((x.flatMap (fun b=>[true,b]))++[false,false]):=by
  change pair [] (cells ((marked x).headD blank::(marked x).tail))=_
  rw [head_tail _ (marked_nonempty x)]
  congr 1
  simp only [marked,cells,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem Tape.load_printed:Prints (fun x:Word=>x) (fun x=>(Tape.load x).file):=by
  have out:Prints (fun x:Word=>x) (fun x=>pair [] ((x.flatMap (fun b=>[true,b]))++[false,false])):=
    (constant _ []).both ((substitute _ (fun b=>[true,b])).append (constant _ [false,false]))
  exact out.congr (fun x=>(Tape.load_file x).symm)

theorem Configuration.initial_printed (D:Decider):
    Prints (fun x:Word=>x) (fun x=>(Configuration.initial D x).file):=by
  apply (constant _ (List.ofFn D.control)).both
  apply words_write;intro i
  by_cases h:i.val=0
  · simpa only [Configuration.initial,if_pos h] using Tape.load_printed
  · simpa only [Configuration.initial,if_neg h] using (constant (fun x:Word=>x) Tape.empty.file)

def Configuration.run (D:Decider) (x:Word):ℕ→Configuration D.q D.k
  | 0=>Configuration.initial D x
  | n+1=>(Configuration.run D x n).next D

theorem Configuration.run_represents (D:Decider) (x:Word) (t:ℕ):
    Represents (WordSimulation.MultiTape.run D.machine (D.initial (Fields.word x)) t) (Configuration.run D x t):=by
  induction t with
  | zero=>exact Configuration.initial_represents D x
  | succ t ih=>exact ih.next D

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.Configuration.initial_printed
#print axioms Paper7.CircuitRace.Configuration.run_represents
