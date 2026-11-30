import Paper7.AlgebraPermissionExposedPackingFormula
import Paper7.AlgebraPermissionExposedInputFile

/-! A width-three arity has a fixed finite unary test. The test reads
each true prefix bit and its own zero terminator from the source tape. -/
namespace Paper7.PermissionExposedArityTest
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedPackingFormula
  WordSimulation.MultiTape.BooleanTree WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def headerOK (m:ℤ→Bool) (s w:ℕ):Prop:=∀i≤w,m (s+i:ℕ)=decide (i<w)
def chunk (a:Term k) (i w:ℕ):Formula k:=Formula.same (decide (i<w)) (.bit (a.plus (.constant i)))
def formula (w:ℕ) (a:Term k):Formula k:=Formula.allOf (List.ofFn (fun i:Fin (w+1)=>chunk a i.val w))

theorem checked (w:ℕ) (a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (room:a.eval v+w<dst):
    Means (formula w a) v m dst (headerOK m (a.eval v) w):=by
  constructor
  · apply (Formula.all_safe ..).mpr
    intro g mem;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
    have reach:(a.plus (.constant j.val)).eval v<dst:=by change a.eval v+j.val<dst;have:=j.isLt;omega
    by_cases h:j.val<w <;> simp only [chunk,h,decide_true,decide_false,Formula.same,ite_true,ite_false,Bool.false_eq_true]
    · exact reach
    · exact ⟨reach,trivial⟩
  · simp only [formula,Formula.all_value,List.all_eq_true,List.mem_ofFn]
    constructor
    · intro h i hi
      let j:Fin (w+1):=⟨i,by omega⟩
      have bit:=h (chunk a i w) ⟨j,rfl⟩
      rw [chunk,Formula.same_value,decide_eq_true_eq] at bit
      exact bit
    · intro h g mem
      obtain ⟨j,rfl⟩:=mem
      rw [chunk,Formula.same_value,decide_eq_true_eq]
      exact h j.val (by have:=j.isLt;omega)

theorem actual {n:ℕ} (F:CNF (Fin n)) (c:Fin F.length) (w:ℕ):
    headerOK (NativeBinary.memory (write F)) (start F c.val) w ↔ w=F[c].length:=by
  constructor
  · intro h
    rcases lt_trichotomy w F[c].length with lo|eq|hi
    · have x:=h w le_rfl;rw [arity F c w lo.le] at x
      rw [decide_eq_true lo,decide_eq_false (Nat.lt_irrefl w)] at x
      contradiction
    · exact eq
    · have x:=h F[c].length hi.le;rw [arity F c F[c].length le_rfl] at x
      rw [decide_eq_false (Nat.lt_irrefl F[c].length),decide_eq_true hi] at x
      contradiction
  · rintro rfl;exact arity F c

#print axioms actual
#print axioms checked
end Paper7.PermissionExposedArityTest
