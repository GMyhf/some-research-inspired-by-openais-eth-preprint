import Paper7.DNNFOriginalPublicSourceFile
import Paper7.DNNFOriginalPublicPortLookup
import Paper7.WordMultiTapeRewindWindow
import Paper7.WordMultiTapeTerminalRuns
import Paper7.WordMultiTapeComposition

/-! The grammar expansion and backward scan share the same physical
three tapes. A fixed composition switches at the detected terminal
state; its output track is both preserved and brought back to cell zero. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
open WordSimulation WordSimulation.MultiTape OrdinarySource DefinitionalCNF
open PublicTree.Width (unary)

def doneMode : Mode→Bool | .done=>true | _=>false

def expandMachine := Streaming.haltMachine expansion doneMode

def beginExpand (a : ℕ) (xs : List Token) := Streaming.config expansion (tokenTape xs) (unary a) ⟨.scan,0,0,[]⟩

def endExpand (a : ℕ) (xs : List Token) := Streaming.config expansion (tokenTape xs) (unary a)
  ⟨.done,xs.length,0,xs.flatMap (expand a)++[.stop]⟩

theorem expanded (a : ℕ) (xs : List Token) :
    run expandMachine (beginExpand a xs) (duration a xs)=endExpand a xs ∧
      expandMachine.table[MultiTape.code (MultiTape.read (endExpand a xs))]=none := by
  have still (m : Mode) (t : Option Token) (v : Option Bool) (h : doneMode m=true) : expansion.transition m t v=⟨m,1,1,none⟩:=by
    cases m <;> simp_all [doneMode,expansion,action]
  constructor
  · rw [expandMachine,beginExpand,Streaming.halt_run _ _ still]
    exact expansion_run ..
  · rw [expandMachine,endExpand,Streaming.halt_table];rfl

def blank (v : Fin 3→Bool) := decide (tags.get v=Tag.stop)
def startCode := RewindWindow.glyph .enter
def backwards : Machine 2 3 3 := RewindWindow.machine 2 blank
def readyMachine := Sequential.machine expandMachine backwards startCode
def start (a : ℕ) (xs : List Token) := Sequential.leftState startCode (beginExpand a xs)

def tape (xs : List Tag) (z : ℤ) := Streaming.sym .stop (xs++[Tag.stop]) z

theorem inside (xs : List Tag) (j : Fin xs.length) : tape xs j.val=xs.get j:=by
  simp [tape,Streaming.sym,List.getElem?_append_left j.isLt]

theorem sentinel (xs : List Tag) : tape xs (-1)=.stop ∧ tape xs xs.length=.stop:=by simp [tape,Streaming.sym]

theorem hardware (a : ℕ) (xs : List Token) (live : Tag.stop∉xs.flatMap (expand a)) :
    let ls:=xs.flatMap (expand a)
    ∃t,t≤duration a xs+ls.length+4 ∧
      let R:=run readyMachine (start a xs) t
      R.head 2=0 ∧ (∀z,R.tape 2 z=tags.put (tape ls z)) ∧ readyMachine.table[MultiTape.code (MultiTape.read R)]=none := by
  let ls:=xs.flatMap (expand a)
  let end_:=endExpand a xs
  have headAt : end_.head 2=(ls.length:ℤ)+1:=by change ((ls++[Tag.stop]).length:ℤ)=_;simp
  have bitsAt (z : ℤ) : end_.tape 2 z=tags.put (tape ls z):=rfl
  have body (j : ℕ) (lo : j<ls.length) : blank (end_.tape 2 j)=false:=by
    rw [bitsAt,blank,tags.exact,inside ls ⟨j,lo⟩]
    exact decide_eq_false (fun e=>live (e ▸ List.get_mem ls ⟨j,lo⟩))
  have left : blank (end_.tape 2 (-1))=true:=by rw [bitsAt,blank,tags.exact,(sentinel ls).1];rfl
  have reset:=RewindWindow.recover end_ 2 blank ls.length headAt body left
  have at_:=expanded a xs
  have first : expandMachine.table[MultiTape.code (MultiTape.read (run expandMachine (beginExpand a xs) (duration a xs)))]=none:=by rw [at_.1];exact at_.2
  have exit_ : backwards.table[MultiTape.code (MultiTape.read (run backwards (Sequential.transfer startCode (run expandMachine (beginExpand a xs) (duration a xs))) (ls.length+3)))]=none:=by
    rw [at_.1];exact reset.2.2.2
  obtain ⟨t,small,halt,eq⟩:=Sequential.stopped_composition expandMachine backwards startCode startCode (beginExpand a xs)
    (duration a xs) (ls.length+3) first exit_
  rw [at_.1] at eq
  change MultiTape.run readyMachine (start a xs) t=_ at eq
  have initial : Sequential.transfer startCode (endExpand a xs)=RewindWindow.entry end_:=rfl
  rw [initial] at eq
  let R:=MultiTape.run (RewindWindow.machine (2:Fin 3) blank) (RewindWindow.entry end_) (ls.length+3)
  change MultiTape.run readyMachine (start a xs) t=Sequential.rightState (endExpand a xs).register R at eq
  have hR : R.head 2=0:=reset.1
  have tR : R.tape=end_.tape:=reset.2.1
  dsimp only
  refine ⟨t,by change t≤duration a xs+ls.length+4;omega,?_,?_,halt⟩
  · exact (congrArg (fun C=>C.head 2) eq).trans hR
  · intro z
    have same : (MultiTape.run readyMachine (start a xs) t).tape 2 z=R.tape 2 z:=congrArg (fun C=>C.tape 2 z) eq
    exact same.trans ((congrFun (congrFun tR 2) z).trans (bitsAt z))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory.hardware
