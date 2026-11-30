import Paper7.CircuitOracleCountDynamicHeader
import Paper7.WordMultiTapeCounterPlacement

/-! A changing count index and the original input length reside on
dedicated persistent register tapes. All arithmetic kernels share a
separate ten-register bank, with a further tape to rewind the input. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountBank
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
abbrev Small := Store Bool 10
abbrev Wide := Store Bool 13
abbrev layout := WordSimulation.MultiTape.Placement.Layout.prefix (show 10≤13 by decide)

def outer (n j back : ℕ) (i : Fin 13) := if i=10 then j else if i=11 then n else if i=12 then back else 0
def bank (n j back : ℕ) (s : Small) := Placement.fill layout (outer n j back) s
def lift (c : Stmt Bool 10) := Placement.rename layout c

theorem placed {s t : Small} {c : Stmt Bool 10} {K : ℕ} (h : Does c s K t) (n j back : ℕ) :
    Does (lift c) (bank n j back s) K (bank n j back t) := Placement.exact h .. 

def empty (out : Word) : Small := ⟨fun _=>0,out⟩
def temp (j B : ℕ) (out : Word) : Small := ⟨fun i=>if i=6 then j else if i=7 then B else 0,out⟩
def start (n j : ℕ) : Data 13 := ⟨0,(bank n j 0 (empty [])).reg,[]⟩

def leading (prefix_ : Word) := true::List.replicate prefix_.length true
def begin_ (prefix_ : Word) : Stmt Bool 13 :=
  .seq (literal (leading prefix_)) (.seq (emitKept 11 4 5 true) (copyAdd 10 6 5))
def opening (prefix_ : Word) (n : ℕ) := leading prefix_++List.replicate n true
def leadFee (m n j : ℕ) := (m+2)+((10*n+3)+(7*j+2))

theorem opened (prefix_ : Word) (n j : ℕ) :
    Does (begin_ prefix_) (bank n j 0 (empty [])) (leadFee prefix_.length n j)
      (bank n j 0 (temp j 0 (opening prefix_ n))) := by
  let a := bank n j 0 (empty [])
  let b : Wide := {a with out:=leading prefix_}
  let h : Wide := {b with out:=opening prefix_ n}
  have L : Does (literal (leading prefix_)) a (prefix_.length+2) b := by
    simpa [a,b,leading,bank,Placement.fill,empty] using print_literal (leading prefix_) a
  have W : Does (emitKept 11 4 5 true) b (10*n+3) h := kept b _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have C := copied h (10:Fin 13) 6 5 (by decide) (by decide) (by decide) (show h.reg 5=0 from rfl)
  have eq : h.set 6 (h.reg 6+h.reg 10)=bank n j 0 (temp j 0 (opening prefix_ n)) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,b,h,bank,outer,Placement.fill,layout,
        WordSimulation.MultiTape.Placement.Layout.prefix,empty,temp,Store.set,update]
    · rfl
  rw [eq] at C
  exact Does.seq L (Does.seq W C)

def beforeInput (prefix_ : Word) (n j : ℕ) := opening prefix_ n++
  (List.replicate (2*Fields.width j+1) true++(false::(prefix_++Fields.natField j)))
def header (prefix_ : Word) := (begin_ prefix_).seq (lift (DynamicHeader.pack prefix_))

theorem header_done (prefix_ : Word) (n j : ℕ) :
    ∃t≤leadFee prefix_.length n j+DynamicHeader.price j prefix_.length,Does (header prefix_) (bank n j 0 (empty [])) t
      (bank n j 0 (temp j (Fields.width j) (beforeInput prefix_ n j))) := by
  let s := temp j 0 []
  obtain ⟨u,le,part⟩ := DynamicHeader.packed s (opening prefix_ n) prefix_ (by rfl)
  have init : BinaryCounter.stage s 0 0 0 0 (opening prefix_ n)=temp j 0 (opening prefix_ n) := by
    apply Store.extensional
    · intro i;fin_cases i <;> rfl
    · rfl
  have end_ : BinaryCounter.stage (s.set 7 (Fields.width (s.reg 6))) 0 0 0 0
      (opening prefix_ n++(List.replicate (2*Fields.width (s.reg 6)+1) true++(false::(prefix_++Fields.natField (s.reg 6)))))=
      temp j (Fields.width j) (beforeInput prefix_ n j) := by
    apply Store.extensional
    · intro i;fin_cases i <;> rfl
    · rfl
  rw [init,end_] at part
  exact ⟨_,Nat.add_le_add_left le _,Does.seq (opened prefix_ n j) (placed part ..)⟩

end Paper7.CircuitLanguages.Relativized.Counter.CountBank
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountBank.header_done
