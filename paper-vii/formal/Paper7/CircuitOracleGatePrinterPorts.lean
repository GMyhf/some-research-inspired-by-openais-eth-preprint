import Paper7.CircuitOracleGatePrinterRepeat
import Paper7.CircuitOracleGatePrinterHeading
import Paper7.CircuitOracleCountBank

/-! Print the oracle arity, raw tag, row-length delimiters and their
inline-constant tags. The persistent row length and witness width are
read from genuine registers and preserved for the wire list. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def firstPorts : Stmt Bool 13 := .seq (emitKept 11 4 5 true) (.seq (emitKept 11 4 5 true)
  (.seq (emitKept 10 4 5 true) (.seq (literal [true,true,false,false,false])
  (.seq (keptPairs 11 4 5) (literal [false,false])))))
def portFee (n w : ℕ) := (10*n+3)+((10*n+3)+((10*w+3)+(6+((7*n+2+(5*n+1))+3))))

theorem ports (n w B : ℕ) (out : Word) :
    Does firstPorts (bank n w 0 (slot 0 B w out)) (portFee n w)
      (bank n w 0 (slot 0 B w (out++portPrefix n w))) := by
  let s := bank n w 0 (slot 0 B w out)
  let a : Wide := {s with out:=out++List.replicate n true}
  let b : Wide := {a with out:=a.out++List.replicate n true}
  let c : Wide := {b with out:=b.out++List.replicate w true}
  let d : Wide := {c with out:=c.out++[true,true,false,false,false]}
  let e : Wide := {d with out:=d.out++ones n}
  have A : Does (emitKept 11 4 5 true) s (10*n+3) a := kept s _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have B_ : Does (emitKept 11 4 5 true) a (10*n+3) b := kept a _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have C : Does (emitKept 10 4 5 true) b (10*w+3) c := kept b _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have D : Does (literal [true,true,false,false,false]) c 6 d := print_literal ..
  have E : Does (keptPairs 11 4 5) d ((7*n+2)+(5*n+1)) e := kept_pairs d _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have F : Does (literal [false,false]) e 3 {e with out:=e.out++[false,false]} := print_literal ..
  have end_ : {e with out:=e.out++[false,false]}=bank n w 0 (slot 0 B w (out++portPrefix n w)) := by
    apply Store.extensional
    · intro i;rfl
    · change (((((out++List.replicate n true)++List.replicate n true)++List.replicate w true)++
        [true,true,false,false,false])++ones n)++[false,false]=out++portPrefix n w
      rw [portPrefix,show 2*n+2+w=n+(n+(w+2)) by omega]
      rw [Fields.unary,List.replicate_add n (n+(w+2)) true,List.replicate_add n (w+2) true,List.replicate_add w 2 true]
      simp [constant,ones,List.append_assoc,List.replicate_succ]
      rw [List.replicate_add (n+n) w true,List.replicate_add n n true]
      simp only [List.append_assoc]
  rw [end_] at F
  exact Does.seq A (Does.seq B_ (Does.seq C (Does.seq D (Does.seq E F))))

def beginFile : Stmt Bool 13 := .seq (copyAdd 10 6 5) (.seq (copyAdd 10 8 5) (add 6 3))
def initialFee (w : ℕ) := (7*w+2)+((7*w+2)+4)

theorem initialized (n w : ℕ) (out : Word) :
    Does beginFile (bank n w 0 (empty out)) (initialFee w) (bank n w 0 (slot (w+3) 0 w out)) := by
  let a := bank n w 0 (empty out)
  let b := a.set 6 (a.reg 6+a.reg 10)
  let c := b.set 8 (b.reg 8+b.reg 10)
  have A := Stmt.copied a (10:Fin 13) 6 5 (by decide) (by decide) (by decide) (show a.reg 5=0 from rfl)
  have B := Stmt.copied b (10:Fin 13) 8 5 (by decide) (by decide) (by decide) (show b.reg 5=0 from rfl)
  have C := added c (6:Fin 13) 3
  have eq : c.set 6 (c.reg 6+3)=bank n w 0 (slot (w+3) 0 w out) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,b,c,slot,bank,outer,layout,Placement.fill,empty,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [eq] at C
  exact Does.seq A (Does.seq B C)

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.ports
