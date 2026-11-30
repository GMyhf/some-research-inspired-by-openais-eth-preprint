import Paper7.CircuitOracleCountIndexField

/-! The payload's changing index contributes exactly twice its binary
width plus one to the outer unary length. Both copies of that width,
the outer terminator, the fixed machine label and the full original
numeric index field are emitted in their actual serialization order. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.DynamicHeader
open BinaryCounter WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
abbrev Tape := BinaryCounter.Tape

def measureAll : Stmt Bool 10 := .cond 6 (.seq (.inc 3) (.emit true)) (.seq loadNumber measure)
def measureFee (j : ℕ) := 1+(7*j+2+((8*j+9)*j+1))

theorem width_field (s : Tape) (out : Word) :
    ∃t≤measureFee (s.reg 6),Does measureAll (stage s 0 0 0 0 out) t
      (stage s 0 (Fields.width (s.reg 6)) 0 0 (out++List.replicate (Fields.width (s.reg 6)) true)) := by
  let j := s.reg 6
  by_cases zero : j=0
  · have z : s.reg 6=0 := zero
    let a := stage s 0 0 0 0 out
    have I : Does (.inc 3) a 1 (a.set 3 1) := Does.inc ..
    have E : Does (.emit true) (a.set 3 1) 1 {a.set 3 1 with out:=out++[true]} := Does.emit ..
    have end_ : {a.set 3 1 with out:=out++[true]}=stage s 0 1 0 0 (out++[true]) := by
      apply Store.extensional
      · intro i;fin_cases i <;> simp +decide [a,stage,slots,BinaryCounter.frame,Store.set,update]
      · rfl
    rw [end_] at E
    rw [z]
    exact ⟨3,by decide,Does.yes (show a.reg 6=0 from zero) (Does.seq I E)⟩
  · obtain ⟨t,le,P⟩ := measured s j 0 0 out
    rw [show width j=Fields.width j from if_neg zero,Nat.zero_add] at P
    refine ⟨_,?_,Does.no (a:=.seq (.inc 3) (.emit true)) (show (stage s 0 0 0 0 out).reg 6≠0 from zero) (Does.seq (fetched s out) P)⟩
    change 1+(7*j+2+t)≤measureFee j
    unfold measureFee;omega

def tail (prefix_ : Word) : Stmt Bool 10 := .seq (emitKept 3 4 5 true)
  (.seq (literal (true::false::prefix_)) (move 3 7))
def pack (prefix_ : Word) : Stmt Bool 10 := .seq measureAll (.seq (tail prefix_) numeral)

theorem header_tail (s : Tape) (B : ℕ) (out prefix_ : Word) (empty : s.reg 7=0) :
    Does (tail prefix_) (stage s 0 B 0 0 out) ((10*B+3)+((prefix_.length+3)+(3*B+1)))
      (stage (s.set 7 B) 0 0 0 0 ((out++List.replicate B true)++(true::false::prefix_))) := by
  let a := stage s 0 B 0 0 out
  let b : Tape := {a with out:=out++List.replicate B true}
  let t : Tape := {b with out:=b.out++(true::false::prefix_)}
  have E : Does (emitKept 3 4 5 true) a (10*B+3) b := kept a _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have W : Does (literal (true::false::prefix_)) b (prefix_.length+3) t := print_literal .. 
  have M := Stmt.moved t (3:Fin 10) 7 (by decide)
  have eq : (t.set 3 0).set 7 (t.reg 7+t.reg 3)=stage (s.set 7 B) 0 0 0 0
      ((out++List.replicate B true)++(true::false::prefix_)) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [t,b,a,stage,slots,BinaryCounter.frame,Store.set,update,empty]
    · rfl
  rw [eq] at M
  exact Does.seq E (Does.seq W M)

def price (j m : ℕ) := let B := Fields.width j
  measureFee j + ((10*B+3)+((m+3)+(3*B+1))+fee j)

theorem packed (s : Tape) (out prefix_ : Word) (empty : s.reg 7=0) :
    let j := s.reg 6
    let B := Fields.width j
    ∃t≤price j prefix_.length,Does (pack prefix_) (stage s 0 0 0 0 out) t
      (stage (s.set 7 B) 0 0 0 0 (out++(List.replicate (2*B+1) true++(false::(prefix_++Fields.natField j))))) := by
  let j := s.reg 6
  let B := Fields.width j
  let a := out++List.replicate B true
  let z := (a++List.replicate B true)++(true::false::prefix_)
  obtain ⟨t,tm,measure_⟩ := width_field s out
  have H := header_tail s B a prefix_ empty
  obtain ⟨u,um,num⟩ := natural (s.set 7 B) z
  have val : (s.set 7 B).reg 6=j := by simp +decide [j,Store.set,update]
  rw [val] at um num
  have bytes : z++Fields.natField j=out++(List.replicate (2*B+1) true++(false::(prefix_++Fields.natField j))) := by
    rw [two_mul,List.replicate_add (B+B) 1 true,List.replicate_add B B true]
    simp only [z,a,List.append_assoc,List.replicate_one,List.cons_append,List.nil_append]
  rw [bytes] at num
  refine ⟨_,?_,Does.seq measure_ (Does.seq H num)⟩
  change t+((10*B+3+((prefix_.length+3)+(3*B+1)))+u)≤price j prefix_.length
  change t≤measureFee j at tm
  change t+_≤measureFee j+((10*B+3+((prefix_.length+3)+(3*B+1)))+fee j)
  omega

end Paper7.CircuitLanguages.Relativized.Counter.DynamicHeader
#print axioms Paper7.CircuitLanguages.Relativized.Counter.DynamicHeader.packed
