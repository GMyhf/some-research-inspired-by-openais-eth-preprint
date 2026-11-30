import Paper7.NormalBarrierSamplingEncoding
import Paper7.WordClassPhysicalLists

/-! A uniform ordinary bit machine turns the raw fair coin tape into
all original w by r by e draw records. Every header, copied bit and
returned record is included in its polynomial physical cost. -/
noncomputable section
namespace Paper7.NormalBarrier.Sampling.Raw
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuotientRecovery
attribute [local irreducible] Prints Computes

structure Input where
  w : ℕ
  r : ℕ
  e : ℕ
  bits : Fin (w*r*e)→Bool

def Input.raw (a : Input) : Word:=List.ofFn a.bits
def Input.source (a : Input) : Word:=pair (tally a.w) (pair (tally a.r) (pair (tally a.e) a.raw))
def Input.draw (a : Input) (i : Fin a.w) (j : Fin a.r) (k : Fin a.e) :=
  a.bits (finProdFinEquiv (finProdFinEquiv (i,j),k))
def Input.block (a : Input) (i : Fin a.w) (j : Fin a.r) : Word:=List.ofFn (a.draw i j)
def Input.row (a : Input) (i : Fin a.w) : Word:=FoldFiles.frames (List.ofFn (a.block i))
def Input.tape (a : Input) : Word:=pair [] (FoldFiles.frames (List.ofFn a.row))

theorem bit_value (a : Input) (i : Fin a.w) (j : Fin a.r) (k : Fin a.e) :
    a.raw[(i.val*a.r+j.val)*a.e+k.val]?.getD false=a.draw i j k := by
  have pos: (i.val*a.r+j.val)*a.e+k.val<a.w*a.r*a.e :=
    by simpa [finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using
      (finProdFinEquiv (finProdFinEquiv (i,j),k)).isLt
  rw [Input.raw,List.getElem?_ofFn,dif_pos pos]
  change a.bits ⟨(i.val*a.r+j.val)*a.e+k.val,pos⟩=a.bits (finProdFinEquiv (finProdFinEquiv (i,j),k))
  apply congrArg a.bits
  apply Fin.ext
  dsimp [finProdFinEquiv]
  ring

abbrev Row:=Σa:Input,Fin a.w
abbrev Cell:=Σz:Row,Fin z.1.r
abbrev Bit:=Σz:Cell,Fin z.1.1.e
def rowSource (z : Row) : Word:=pair z.1.source (tally z.2.val)
def cellSource (z : Cell) : Word:=pair (rowSource z.1) (tally z.2.val)
def bitSource (z : Bit) : Word:=pair (cellSource z.1) (tally z.2.val)

theorem bit : Flag bitSource (fun z=>z.1.1.1.draw z.1.1.2 z.1.2 z.2) := by
  let s:=bitSource
  have raw:Prints s (fun z=>z.1.1.1.raw):=(copy s).first.first.first.second.second.second
  have r:Num s (fun z=>z.1.1.1.r):=(copy s).first.first.first.second.first
  have e:Num s (fun z=>z.1.1.1.e):=(copy s).first.first.first.second.second.first
  have i:Num s (fun z=>z.1.1.2.val):=(copy s).first.first.second
  have j:Num s (fun z=>z.1.2.val):=(copy s).first.second
  have k:Num s (fun z=>z.2.val):=(copy s).second
  have index:=Capped.totalize (MainUniform.Numbers.plus
    (MainUniform.Numbers.mul (MainUniform.Numbers.plus
      (MainUniform.Numbers.mul i.computes r.computes) j.computes) e.computes) k.computes)
  exact (at_bit raw index).congr (fun z=>congrArg (fun b=>[b]) (bit_value z.1.1.1 z.1.1.2 z.1.2 z.2))

theorem block : Prints cellSource (fun z=>z.1.1.block z.1.2 z.2) :=
  vector cellSource (fun z=>z.1.1.e) (fun z=>z.1.1.draw z.1.2 z.2)
    (copy cellSource).first.first.second.second.first bit

theorem row : Prints rowSource (fun z=>z.1.row z.2) := by
  have piece:Prints cellSource (fun z=>pair (z.1.1.block z.1.2 z.2) []) :=
    block.both (constant cellSource [])
  apply (ChoiceGrid.collect rowSource (fun z=>z.1.r)
    (fun z j=>pair (z.1.block z.2 j) []) (copy rowSource).first.second.first piece).congr
  intro z
  rw [Input.row,List.ofFn_eq_map]
  induction List.finRange z.1.r with
  | nil=>rfl
  | cons j js ih=>
      change pair (z.1.block z.2 j) []++_=pair (z.1.block z.2 j) _
      rw [←List.flatMap_def,ih]
      simp [Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem prepared : Prints Input.source Input.tape := by
  have piece:Prints rowSource (fun z=>pair (z.1.row z.2) []):=row.both (constant rowSource [])
  have rows:=ChoiceGrid.collect Input.source (fun a=>a.w) (fun a i=>pair (a.row i) [])
    (copy Input.source).first piece
  apply ((constant Input.source []).both rows).congr
  intro a
  apply congrArg (pair [])
  change _=FoldFiles.frames (List.ofFn a.row)
  rw [List.ofFn_eq_map]
  induction List.finRange a.w with
  | nil=>rfl
  | cons i js ih=>
      change pair (a.row i) []++_=pair (a.row i) _
      rw [←List.flatMap_def,ih]
      simp [Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem entropy (a : Input) : a.raw.length=a.w*a.r*a.e := List.length_ofFn

end Paper7.NormalBarrier.Sampling.Raw
#print axioms Paper7.NormalBarrier.Sampling.Raw.prepared
