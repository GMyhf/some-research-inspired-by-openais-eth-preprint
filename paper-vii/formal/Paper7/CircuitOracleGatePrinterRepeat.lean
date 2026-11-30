import Paper7.CircuitOracleGatePrinterBytes
import Paper7.CircuitOracleCounterMacros

/-! Emit a tagged constant for each unit of a runtime length. Copying
and restoring its source register and every individual output bit are
charged on the same physical arithmetic tapes. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def ones (h : ℕ) := (List.replicate h true).flatMap constant
def repeated (i : Fin k) : Stmt Bool k := .loop i (.seq (.dec i) (literal (constant true)))
def work (s : Store Bool k) (i : Fin k) (v : ℕ) (out : Word) : Store Bool k := {s.set i v with out:=out}

theorem repeated_run (s : Store Bool k) (i : Fin k) (v : ℕ) (out : Word) :
    Does (repeated i) (work s i v out) (5*v+1) (work s i 0 (out++ones v)) := by
  induction v generalizing out with
  | zero=>simpa [repeated,ones] using (Does.stop (i:=i) (a:=.seq (.dec i) (literal (constant true)))
      (s:=work s i 0 out) (by simp [work,Store.set,update]))
  | succ v ih=>
    let a := work s i (v+1) out
    let b := work s i v out
    let u := out++constant true
    have eq : a.set i (a.reg i-1)=b := by
      apply Store.extensional
      · intro j;by_cases same : j=i <;> simp [a,b,work,Store.set,update,same]
      · rfl
    have D : Does (.dec i) a 1 b := eq ▸ Does.dec a i
    have L : Does (literal (constant true)) b 3 (work s i v u) := print_literal .. 
    have path := Does.again (show a.reg i≠0 by simp [a,work,Store.set,update]) (Does.seq D L) (ih u)
    rw [show 5*(v+1)+1=1+(1+3)+(5*v+1) by omega]
    simpa only [repeated,ones,List.replicate_succ,List.flatMap_cons,u,List.append_assoc] using path

def keptPairs (i d q : Fin k) : Stmt Bool k := .seq (copyAdd i d q) (repeated d)

theorem kept_pairs (s : Store Bool k) (i d q : Fin k) (dif : i≠d) (iq : i≠q) (dq : d≠q)
    (ed : s.reg d=0) (eq : s.reg q=0) :
    Does (keptPairs i d q) s ((7*s.reg i+2)+(5*s.reg i+1)) {s with out:=s.out++ones (s.reg i)} := by
  have C := Stmt.copied s i d q dif iq dq eq
  have R := repeated_run s d (s.reg i) s.out
  have start : work s d (s.reg i) s.out=s.set d (s.reg d+s.reg i) := by rw [ed,Nat.zero_add];rfl
  have end_ : work s d 0 (s.out++ones (s.reg i))={s with out:=s.out++ones (s.reg i)} := by
    rw [work,←ed,set_self]
  rw [start,end_] at R
  exact Does.seq C R

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.kept_pairs
