import Paper7.DNNFOriginalPublicDirectoryHalting
import Paper7.WordMultiTapePlacedState

/-! One six-tape ordinary machine assembles the source-address directory
from the unexpanded tree/bag/clause geometry. The third physical tape
is passed in place between the expansion and directory phases. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.PortMachine
open WordSimulation WordSimulation.MultiTape
open Directory

def front : Placement.Layout 3 6 := .prefix (by decide)
def back : Placement.Layout 4 6 where
  slot:=![2,3,4,5]
  lookup:=![none,none,some 0,some 1,some 2,some 3]
  lookup_slot:=by intro j;fin_cases j <;> rfl
  slot_lookup:=by intro j i h;fin_cases j <;> fin_cases i <;> first | rfl | cases h

def lanes := Placement.Layout.refl 3
def empty (q : ℕ) : Config q 6 3 := ⟨fun _=>false,fun _=>0,fun _ _ _=>false⟩
def first := Placement.machine front lanes readyMachine
def second := Placement.machine back lanes markedMachine
def enter := (startScanner []).register
def machine := Sequential.machine first second enter
def initial (a : ℕ) (ts : List Token) := Sequential.leftState enter (Placement.fill front lanes (empty _) (start a ts))

theorem handoff (R : Config (3+2+1) 3 3) (xs : List Tag) (head : R.head 2=0)
    (bits : ∀z,R.tape 2 z=tags.put (tape xs z)) :
    Placement.restrict back lanes (Sequential.transfer enter (Placement.fill front lanes (empty _) R))=startScanner xs := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext j;fin_cases j
    · exact head
    · rfl
    · rfl
    · rfl
  · funext j z h;fin_cases j
    · exact congrFun (bits z) h
    · rfl
    · rfl
    · rfl

theorem run (a : ℕ) (ts : List Token) (live : Tag.stop∉ts.flatMap (expand a)) :
    let xs:=ts.flatMap (expand a)
    let out:=collection xs
    ∃n,n≤duration a ts+xs.length+scanWork xs+7 ∧
      let R:=MultiTape.run machine (initial a ts) n
      R.head 5=out.length ∧ (∀z,R.tape 5 z=markBits (Streaming.sym .seal out z)) ∧
      machine.table[MultiTape.code (MultiTape.read R)]=none := by
  let xs:=ts.flatMap (expand a)
  obtain ⟨u,hu,reset,bits,halt⟩:=hardware a ts live
  let small:=MultiTape.run readyMachine (start a ts) u
  let init:=Placement.fill front lanes (empty _) (start a ts)
  let mid:=Placement.fill front lanes (empty _) small
  have firstRun : MultiTape.run first init u=mid:=Placement.run_fill .. 
  have firstStop : first.table[MultiTape.code (MultiTape.read (MultiTape.run first init u))]=none:=by
    rw [firstRun]
    apply (Placement.stopped_exact front lanes readyMachine mid).2
    rw [show Placement.restrict front lanes mid=small from Placement.restrict_fill ..]
    exact halt
  have matched:=handoff small xs reset bits
  let D:=Sequential.transfer enter mid
  have chosen : Placement.restrict back lanes D=startScanner xs:=matched
  obtain ⟨v,hv,rows,stopRows⟩:=marked_scan xs live
  let result:=MultiTape.run second D v
  have projection : Placement.restrict back lanes result=MultiTape.run markedMachine (startScanner xs) v:=by
    exact (Placement.run_exact back lanes markedMachine D v).trans (congrArg (fun c=>MultiTape.run markedMachine c v) chosen)
  have finalState:=projection.trans rows
  have height : result.head 5=(collection xs).length:=by
    exact congrArg (fun c=>c.head 3) finalState
  have image (z : ℤ) : result.tape 5 z=markBits (Streaming.sym .seal (collection xs) z):=by
    exact congrArg (fun c=>c.tape 3 z) finalState
  have secStop : second.table[MultiTape.code (MultiTape.read (MultiTape.run second (Sequential.transfer enter (MultiTape.run first init u)) v))]=none:=by
    rw [firstRun]
    apply (Placement.stopped_exact back lanes markedMachine result).2
    rw [projection];exact stopRows
  obtain ⟨n,hn,end_,combined⟩:=Sequential.stopped_composition first second enter enter init u v firstStop secStop
  rw [firstRun] at combined
  change MultiTape.run machine (initial a ts) n=Sequential.rightState mid.register result at combined
  dsimp only
  refine ⟨n,?_,(congrArg (fun c=>c.head 5) combined).trans height,fun z=>(congrArg (fun c=>c.tape 5 z) combined).trans (image z),end_⟩
  change n≤duration a ts+xs.length+scanWork xs+7
  change u≤duration a ts+xs.length+4 at hu
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.PortMachine
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.PortMachine.run
