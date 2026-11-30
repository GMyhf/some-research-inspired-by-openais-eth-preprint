import Paper7.CircuitLanguageResidueArithmetic

/-! Conjoin physical unsigned word comparisons on a single reusable
scratch area. The preceding accumulator and every source operand
are preserved across the comparator's internal bit scans. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueArithmetic
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

structure Check where
  left : ℕ
  right : ℕ
  expected : Bool

def Check.answer (c : Check) (value : ℕ→ℕ) := decide (value c.left<value c.right)==c.expected
def Check.rows (w s : ℕ) (c : Check) := lessRows w c.left c.right (s+1)++
  [gate s (s+1) s (fun acc checked=>acc && (checked==c.expected))]
def Check.good (c : Check) (m : ℤ→Bool) (v : ℕ→ℕ) (w s : ℕ) : Prop:=
  c.left+w≤s ∧ c.right+w≤s ∧ v c.left<2^w ∧ v c.right<2^w ∧
  view m c.left w=BitStream.low w (v c.left) [] ∧ view m c.right w=BitStream.low w (v c.right) []

theorem Check.execute (c : Check) (w s : ℕ) (m : ℤ→Bool) (v : ℕ→ℕ) (formed : c.good m v w s) :
    let m':=Interpreter.rows 0 m (c.rows w s)
    m' s=(m s && c.answer v) ∧ ∀j : ℕ,j<s→m' j=m j := by
  obtain ⟨ha,hb,hx,hy,ax,by_⟩:=formed
  let bank:=Interpreter.rows 0 m (lessRows w c.left c.right (s+1))
  have result:=less_value w c.left c.right (s+1) _ _ m (by omega) (by omega) hx hy ax by_
  have old:=less_previous w c.left c.right (s+1) m (by omega) (by omega)
  simp only [Check.rows,rows_append,Interpreter.rows]
  constructor
  · change writeRow 0 bank (gate s (s+1) s _) s=_
    rw [gate_value,if_pos rfl]
    rw [show bank s=m s from old s (by omega),show bank (s+1:ℕ)=_ from result];rfl
  · intro j hj
    change writeRow 0 bank (gate s (s+1) s _) j=_
    rw [gate_value,if_neg (by omega : (j:ℤ)≠s)]
    exact old j (by omega)

def compute (w s : ℕ) (checks : List Check) := checks.flatMap (Check.rows w s)
theorem compare_all (checks : List Check) (w s : ℕ) (m : ℤ→Bool) (v : ℕ→ℕ)
    (formed : ∀c∈checks,c.good m v w s) :
    let m':=Interpreter.rows 0 m (compute w s checks)
    m' s=(m s && checks.all (fun c=>c.answer v)) ∧ ∀j : ℕ,j<s→m' j=m j := by
  induction checks generalizing m with
  | nil=>simp [compute,rows]
  | cons c cs ih=>
    let b:=Interpreter.rows 0 m (c.rows w s)
    obtain ⟨bit,old⟩:=c.execute w s m v (formed c List.mem_cons_self)
    have tail (j : Check) (mem : j∈cs) : j.good b v w s := by
      obtain ⟨x,y,l,r,a,e⟩:=formed j (List.mem_cons_of_mem _ mem)
      exact ⟨x,y,l,r,(below_view m b s j.left w old x).trans a,(below_view m b s j.right w old y).trans e⟩
    obtain ⟨done_,same⟩:=ih b tail
    simp only [compute,List.flatMap_cons,rows_append,List.all_cons]
    exact ⟨done_.trans (by rw [show b s=_ from bit,Bool.and_assoc]),fun j hj=>(same j hj).trans (old j hj)⟩

structure Test (k : ℕ) where
  left : Term k
  right : Term k
  expected : Bool
def Test.at_ (c : Test k) (v : Fin k→ℕ) : Check:=⟨c.left.eval v,c.right.eval v,c.expected⟩
def Test.family (c : Test k) (w s : Term k) := Family.seq (lessTemplate w c.left c.right (s.plus (.constant 1)))
  (gateTemplate s (s.plus (.constant 1)) s (fun acc checked=>acc && (checked==c.expected)))
def templateChecks (w s : Term k) : List (Test k)→Family k | []=>.empty | c::cs=>.seq (c.family w s) (templateChecks w s cs)
theorem checks_template (checks : List (Test k)) (w s : Term k) (v : Fin k→ℕ) :
    (templateChecks w s checks).rows v=compute (w.eval v) (s.eval v) (checks.map (fun c=>c.at_ v)) := by
  induction checks with
  | nil=>rfl
  | cons c cs ih=>simp only [templateChecks,Family.rows,Test.family,less_template,gateTemplate,Term.plus,Term.eval,Bin.eval,
      compute,List.map_cons,List.flatMap_cons,Check.rows,Test.at_,ih,List.append_assoc];rfl
end Paper7.CircuitLanguages.Preparation.ResidueArithmetic
#print axioms Paper7.CircuitLanguages.Preparation.ResidueArithmetic.compare_all
