import Paper7.CircuitOracleGatePrinterField
import Paper7.CircuitOracleGatePrinterBytes

/-! Write the actual variable-width file header. Its width is computed
from w+3. Both the number of inputs and the one gate are emitted at
that computed width, followed by the original oracle gate tag. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def down3 : Stmt Bool 10 := .seq (.dec 6) (.seq (.dec 6) (.dec 6))

theorem lowered (w B h : ℕ) (out : Word) : Does down3 (slot (w+3) B h out) 3 (slot w B h out) := by
  have one (j : ℕ) : Does (.dec 6) (slot (j+1) B h out) 1 (slot j B h out) := by
    let s := slot (j+1) B h out
    have D : Does (.dec 6) s 1 (s.set 6 (s.reg 6-1)) := Does.dec ..
    have eq : s.set 6 (s.reg 6-1)=slot j B h out := by
      apply Store.extensional
      · intro i;fin_cases i <;> simp +decide [s,slot,Store.set,update]
      · rfl
    exact eq ▸ D
  exact Does.seq (one (w+2)) (Does.seq (one (w+1)) (one w))

def replaceOne : Stmt Bool 10 := .seq (clear 6) (.inc 6)

theorem removed (w B h : ℕ) (out : Word) : Does (clear 6) (slot w B h out) (2*w+1) (slot 0 B h out) := by
  let s := slot w B h out
  have M := cleared s (6:Fin 10)
  have eq : s.set 6 0=slot 0 B h out := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,slot,Store.set,update]
    · rfl
  exact eq ▸ M

theorem replaced (w B h : ℕ) (out : Word) : Does replaceOne (slot w B h out) (2*w+1+1) (slot 1 B h out) := by
  let s := slot 0 B h out
  have I : Does (.inc 6) s 1 (s.set 6 (s.reg 6+1)) := Does.inc ..
  have eq : s.set 6 (s.reg 6+1)=slot 1 B h out := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,slot,Store.set,update]
    · rfl
  exact Does.seq (removed w B h out) (eq ▸ I)

def heading : Stmt Bool 10 := .seq measure (.seq down3 (.seq fixedField (.seq replaceOne
  (.seq fixedField (.seq (.emit true) (clear 6))))))
def headingFee (w B : ℕ) := measureFee (w+3)+(3+(fieldFee w B+((2*w+1+1)+(fieldFee 1 B+(1+3)))))

theorem heading_done (w h : ℕ) (out : Word) :
    ∃t≤headingFee w (bits w),Does heading (slot (w+3) 0 h out) t (slot 0 (bits w) h (out++opening w (bits w))) := by
  let B := bits w
  let a := out++Fields.unary B
  let b := a++CircuitEncoding.Code.field B w
  let v := b++CircuitEncoding.Code.field B 1
  have fit := fits w
  obtain ⟨t,le,M⟩ := measured (w+3) h out
  obtain ⟨u,lu,F⟩ := rendered w B h a (by change w<2^bits w;omega)
  obtain ⟨z,lz,G⟩ := rendered 1 B h b (by change 1<2^bits w;omega)
  have E : Does (.emit true) (slot 1 B h v) 1 (slot 1 B h (v++[true])) := Does.emit ..
  have P := Does.seq M (Does.seq (lowered w B h a) (Does.seq F (Does.seq (replaced w B h b) (Does.seq G
    (Does.seq E (removed 1 B h (v++[true])))))))
  refine ⟨t+(3+(u+(2*w+1+1+(z+(1+3))))),?_,?_⟩
  · change t+(3+(u+(2*w+1+1+(z+(1+3)))))≤headingFee w B
    unfold headingFee;omega
  · simpa only [v,b,a,List.append_assoc,opening] using P

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.heading_done
