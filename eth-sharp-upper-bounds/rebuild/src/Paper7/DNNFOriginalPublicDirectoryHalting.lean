import Paper7.DNNFOriginalPublicSourceHandoff
import Paper7.WordMultiTapePreset

/-! The directory scanner starts with two genuinely blank counter tapes.
A one-step table marks their two origins, and fixed sequential control
switches into the scanner. The final blank-port record triggers a halt. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
open WordSimulation WordSimulation.MultiTape

def terminal : Phase→Bool | .done=>true | _=>false
def scanMachine := Cursors.haltMachine driver (fun ph _=>terminal ph)

def scanStart (xs : List Tag) := Cursors.frame driver (inputs (tape xs)) (state .main 0 0 0 [])
def collection (xs : List Tag) := ((entries 0 xs)++[(Tag.stop,xs.length)]).flatMap record
def scanEnd (xs : List Tag) := Cursors.frame driver (inputs (tape xs)) (state .done (xs.length+1:ℕ) (xs.length+1:ℕ) 0 (collection xs))
def scanWork (xs : List Tag) := work 0 xs+(2*xs.length+3)

theorem scanned (xs : List Tag) (live : Tag.stop∉xs) :
    run scanMachine (scanStart xs) (scanWork xs)=scanEnd xs ∧
      scanMachine.table[MultiTape.code (MultiTape.read (scanEnd xs))]=none := by
  have still (ph : Phase) (x : Fin 3→Tag) (stop : terminal ph=true) : driver.transition ph x=⟨ph,fun _=>1,none⟩:=by
    cases ph <;> simp_all [terminal,driver,decision]
    funext j;fin_cases j <;> rfl
  have loaded : Loaded (tape xs) 0 xs:=by intro j;simp only [Nat.zero_add];exact inside xs j
  constructor
  · unfold scanMachine scanStart
    rw [Cursors.halt_run driver terminal still]
    exact complete _ xs loaded live (sentinel xs).2
  · exact Cursors.inactive driver (fun ph _=>terminal ph) _ _ rfl

def raw (xs : List Tag) : Config 1 4 3 :=
  ⟨fun _=>false,fun _=>0,![fun z=>tags.put (tape xs z),fun _ _=>false,fun _ _=>false,fun _ _=>false]⟩

def markers : Fin 4→Option (Fin 3→Bool) := ![none,some (tags.put (.bit true)),some (tags.put (.bit true)),none]
def dispatch := phases.put .main

theorem blankTag : tags.put .stop=(fun _=>false):=by funext h;fin_cases h <;> rfl
theorem blankMark : markBits .seal=(fun _=>false):=by funext h;fin_cases h <;> rfl

theorem marked (xs : List Tag) :
    Sequential.transfer dispatch (Preset.paint markers (raw xs))=scanStart xs := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;fin_cases i <;> rfl
  · funext i z h
    fin_cases i
    · change (if z=0 then (none : Option (Fin 3→Bool)).getD (tags.put (tape xs z)) h else tags.put (tape xs z) h)=_
      split <;> rfl
    · change (if z=0 then tags.put (.bit true) h else false)=tags.put (origin z) h
      by_cases x : z=0 <;> simp [origin,x,blankTag]
    · change (if z=0 then tags.put (.bit true) h else false)=tags.put (origin z) h
      by_cases x : z=0 <;> simp [origin,x,blankTag]
    · change (if z=0 then false else false)=markBits (Streaming.sym .seal [] z) h
      simp [Streaming.sym,blankMark]

def markedMachine := Sequential.machine (Preset.machine markers) scanMachine dispatch
def startScanner (xs : List Tag) := Sequential.leftState dispatch (raw xs)

theorem marked_scan (xs : List Tag) (live : Tag.stop∉xs) :
    ∃t,t≤scanWork xs+2 ∧
      run markedMachine (startScanner xs) t=Sequential.rightState (fun _=>true) (scanEnd xs) ∧
      markedMachine.table[MultiTape.code (MultiTape.read (run markedMachine (startScanner xs) t))]=none := by
  have A : run (Preset.machine markers) (raw xs) 1=Preset.paint markers (raw xs):=Preset.one _ _ rfl
  have stop : (Preset.machine markers).table[MultiTape.code (MultiTape.read (run (Preset.machine markers) (raw xs) 1))]=none:=by
    rw [A];exact Preset.stopped .. 
  have B:=scanned xs live
  obtain ⟨t,bound,eq⟩:=Sequential.execute_by (Preset.machine markers) scanMachine dispatch dispatch (raw xs) 1 (scanWork xs) stop
  rw [A,marked,B.1] at eq
  refine ⟨t,by omega,eq,?_⟩
  dsimp only [markedMachine,startScanner]
  simp only [eq,Sequential.right_stopped]
  exact B.2

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory.marked_scan
