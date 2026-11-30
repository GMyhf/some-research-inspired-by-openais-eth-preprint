import Paper7.NormalBarrierBestRowMeaning
import Paper7.NormalBarrierOwnedTemplateFiles
import Paper7.NormalBarrierPrimeEnumeration

/-! The final transducer reads the retained winning bucket word and all
w pinned bucket words. It emits the count and every reconstructed w-bit
word, in increasing live-bucket order, by actual indexed reads. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.DecodeFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open OwnedTemplateFiles QuotientRecovery
attribute [local irreducible] Prints Computes

structure Input where
  p : ℕ
  w : ℕ
  main : Fin p→Bool
  rows : Fin w→Fin p→Bool
def Input.mainWord (a : Input) : Word:=List.ofFn a.main
def Input.rowWord (a : Input) (j : Fin a.w) : Word:=List.ofFn (a.rows j)
def Input.source (a : Input) : Word:=pair a.mainWord (table a.rowWord)
def Input.buckets (a : Input) : List (Fin a.p):=(List.finRange a.p).filter a.main
def Input.word (a : Input) (r : Fin a.p) : Word:=List.ofFn (fun j=>a.rows j r)
def Input.answers (a : Input) : List Word:=a.buckets.map a.word
def Input.count (a : Input):=(Sampling.File.ones a.mainWord).length
def Input.answer (a : Input) : Word:=pair (tally a.count) (FoldFiles.frames a.answers)
abbrev AtRow:=At Input.p
def AtRow.source:=indexed Input.source Input.p
abbrev AtRow.width (a : AtRow):=a.1.w
abbrev AtBit:=At AtRow.width
def AtBit.source:=indexed AtRow.source AtRow.width

theorem frames_map (xs : List α) (f : α→Word) :
    FoldFiles.frames (xs.map f)=xs.flatMap (fun x=>pair (f x) []) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
      change pair (f x) (FoldFiles.frames (xs.map f))=_
      rw [PrimeFile.frame_pair,ih,List.flatMap_cons]

theorem frames_filter (xs : List α) (pred : α→Bool) (f : α→Word) :
    FoldFiles.frames ((xs.filter pred).map f)=xs.flatMap (fun x=>if pred x then pair (f x) [] else []) := by
  rw [frames_map]
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:pred x <;>simp [h,ih]

theorem AtBit.flag : Flag AtBit.source (fun a=>a.1.1.rows a.2 a.1.2) := by
  have raw:Prints AtBit.source (fun a=>(a.1.1.rowWord a.2)):=
    OwnedTemplateFiles.select (fun a:AtBit=>a.1.1.rowWord) (copy AtBit.source).first.first.second Sigma.snd (copy AtBit.source).second
  have index:Num AtBit.source (fun a=>a.1.2.val):=(copy AtBit.source).first.second
  apply (at_bit raw index).congr
  intro a;simp [Input.rowWord]

theorem AtRow.word : Prints AtRow.source (fun a=>a.1.word a.2) := by
  have width:Num AtRow.source AtRow.width:=
    count (fun a:AtRow=>a.1.rowWord) (copy AtRow.source).first.second
  exact vector AtRow.source AtRow.width (fun a j=>a.1.rows j a.2) width AtBit.flag

theorem AtRow.live : Flag AtRow.source (fun a=>a.1.main a.2) := by
  apply (at_bit (copy AtRow.source).first.first (copy AtRow.source).second).congr
  intro a;simp [Input.mainWord]

theorem ordinary : Prints Input.source Input.answer := by
  have p:Num Input.source Input.p:=((copy Input.source).first.length_).congr (fun a=>by simp only [Input.mainWord,List.length_ofFn])
  have marked:Prints AtRow.source (fun a=>if a.1.main a.2 then pair (a.1.word a.2) [] else []):=
    NativeDfsLeaf.MaskFile.choose AtRow.live (AtRow.word.both (constant _ [])) (constant _ [])
  have output:=ChoiceGrid.collect Input.source Input.p
    (fun a j=>if a.main j then pair (a.word j) [] else []) p marked
  have count_:Num Input.source Input.count:=BestRowFile.population (copy Input.source).first
  apply (count_.both output).congr
  intro a
  apply congrArg (pair (tally a.count))
  exact (frames_filter (List.finRange a.p) a.main a.word).symm

end Paper7.NormalBarrier.Isolation.DecodeFile
#print axioms Paper7.NormalBarrier.Isolation.DecodeFile.ordinary
