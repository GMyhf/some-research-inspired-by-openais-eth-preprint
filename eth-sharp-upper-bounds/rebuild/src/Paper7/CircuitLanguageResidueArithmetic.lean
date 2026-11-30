import Paper7.NativeBinaryMultiplyTemplate
import Paper7.NativeBinaryCompareTemplate
import Paper7.CircuitLanguageResidueCertificate

/-! Wide binary multiplication and addition for a residue certificate.
All input parameters are arrays on the bit memory. The same finite
template covers every runtime width and every candidate quotient. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueArithmetic
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def base (w : ℕ) := 5*w
def productCell (w : ℕ) := acc (base w) w w
def sumCell (w : ℕ) := productCell w+w
def stop (w : ℕ) := sumCell w+w
def arithmetic (w : ℕ) := mulRows w w 0 w (base w) (sumCell w)++
  addRows w (productCell w) (2*w) (sumCell w) (stop w) false
def start (w : Term k) := (.constant 5 : Term k).times w
def prod (w : Term k) := accTerm (start w) w w
def total (w : Term k) := (prod w).plus w
def last_ (w : Term k) := (total w).plus w
def code (w : Term k) : Family k := .seq (mulTemplate w w (.constant 0) w (start w) (total w))
  (addTemplate w (prod w) ((.constant 2 : Term k).times w) (total w) (last_ w) false)

theorem template (w : Term k) (v : Fin k→ℕ) : (code w).rows v=arithmetic (w.eval v) := by
  simp only [code,Family.rows,mul_template,add_template,last_,total,prod,acc_term,start,Term.times_value,
    Term.plus,Term.eval,Bin.eval,arithmetic,base,productCell,sumCell,stop]

theorem computed (w p z r : ℕ) (m : ℤ→Bool) (hz : z<2^w)
    (hp : view m 0 w=BitStream.low w p []) (hZ : view m w w=BitStream.low w z [])
    (hr : view m (2*w) w=BitStream.low w r []) :
    let m':=rows 0 m (arithmetic w)
    view m' (sumCell w) w=BitStream.low w (p*z+r) [] ∧ ∀j : ℕ,j<base w→m' j=m j := by
  let d:=base w
  let v:=rows 0 m (mulRows w w 0 w d (sumCell w))
  have a:0+w≤d:=by dsimp [d,base];omega
  have b:w+w≤d:=by dsimp [d,base];omega
  have e : d≤productCell w:=by dsimp [d,base,productCell,acc];omega
  have term:=mul_value w w 0 w d (sumCell w) p z m a b le_rfl hz hp hZ
  have unchanged:=mul_old w w 0 w d (sumCell w) m a b le_rfl
  have rr:2*w+w≤d:=by dsimp [d,base];omega
  have intact:= (below_view m v d (2*w) w unchanged rr).trans hr
  have left : productCell w+w≤sumCell w:=le_rfl
  have right : 2*w+w≤sumCell w:=rr.trans (e.trans (Nat.le_add_right ..))
  have limit : sumCell w+w≤stop w:=le_rfl
  have ans:=add_value w (productCell w) (2*w) (sumCell w) (stop w) (p*z) r v false left right limit term intact
  simp only [BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero] at ans
  simp only [arithmetic,rows_append]
  refine ⟨ans,fun j old=>?_⟩
  exact (add_old w (productCell w) (2*w) (sumCell w) (stop w) v false left right limit j
    (old.trans_le (e.trans (Nat.le_add_right ..)))).trans (unchanged j old)

theorem less_previous (w a b s : ℕ) (m : ℤ→Bool) (ha : a+w≤s) (hb : b+w≤s) (j : ℕ) (old : j<s) :
    rows 0 m (lessRows w a b s) j=m j := by
  let v:=writeRow 0 m (setCarry s false)
  change rows 0 v (compareRows w a b s) j=m j
  rw [compare_old w a b s v ha hb j old]
  simp only [v,setCarry,gate_value,if_neg (by omega : (j:ℤ)≠s)]
end Paper7.CircuitLanguages.Preparation.ResidueArithmetic
#print axioms Paper7.CircuitLanguages.Preparation.ResidueArithmetic.computed
