import Paper7.CircuitLanguageResidueSlices
import Paper7.CircuitLanguageResidueWordTest

/-! Fetch all binary operands from the specified input slices. Successive
writes retain the previous words and the enclosing verifier's input. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueOperands
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree

inductive Field (k : ℕ) where | block (a h : Term k) | one

def Field.valid (f : Field k) (v : Fin k→ℕ) (N : ℕ):Prop:=match f with
  | .block a h=>a.eval v+h.eval v≤N | .one=>True
def Field.value (f : Field k) (v : Fin k→ℕ) (raw : ℤ→Bool):ℕ:=match f with
  | .block a h=>ResidueSlices.number raw (a.eval v) (h.eval v) | .one=>1
def Field.code (f : Field k) (w b : Term k):Family k:=match f with
  | .block a h=>ResidueSlices.word w a h b
  | .one=>ResidueSlices.paint w b (.branch (ResidueSlices.index k) (.constant 0) (.fixed true) (.fixed false))

theorem Field.loaded (f : Field k) (w b : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool)
    (N : ℕ) (ok : f.valid v N) (fits : N≤b.eval v) (data : agree N m raw) :
    let out:=rows 0 m ((f.code w b).rows v)
    view out (b.eval v) (w.eval v)=BitStream.low (w.eval v) (f.value v raw) [] ∧
      ∀i : ℕ,i<b.eval v→ out i=m i:=by
  cases f with
  | block a h=>exact ResidueSlices.loaded w a h b v m raw N ok fits data
  | one=>
    let f : Formula (k+1):=.branch (ResidueSlices.index k) (.constant 0) (.fixed true) (.fixed false)
    have safe (i : ℕ) (_hi : i<w.eval v):f.safe (extend v i) (b.eval v):=UniformTableau.branch_safe _ _ _ _ _ _ trivial trivial
    obtain ⟨bits,old⟩:=ResidueSlices.painted w b f v m safe
    refine ⟨(low_at ..).mpr ?_,old⟩;intro i
    apply (bits i).trans
    apply Bool.eq_iff_iff.mpr
    simp [f,ResidueSlices.index,Term.eval,extend,Field.value,Nat.testBit_one_eq_true_iff_self_eq_zero,Formula.value,Formula.tree]
    split <;> simp_all [Expr.value]

def pack (w b : Term k) : List (Field k)→Family k
  | []=>.empty | f::fs=>.seq (f.code w b) (pack w (b.plus w) fs)
theorem packed (fs : List (Field k)) (w b : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) (N : ℕ)
    (bounds : ∀f∈fs,f.valid v N) (fits : N≤b.eval v) (data : agree N m raw) :
    let out:=rows 0 m ((pack w b fs).rows v)
    (∀i : Fin fs.length,view out (b.eval v+i.val*w.eval v) (w.eval v)=BitStream.low (w.eval v) ((fs.get i).value v raw) []) ∧
      ∀j : ℕ,j<b.eval v→ out j=m j:=by
  induction fs generalizing b m with
  | nil=>exact ⟨fun i=>i.elim0,fun _ _=>rfl⟩
  | cons f fs ih=>
    let D:=rows 0 m ((f.code w b).rows v)
    let E:=rows 0 D ((pack w (b.plus w) fs).rows v)
    have eq : (b.plus w).eval v=b.eval v+w.eval v:=rfl
    obtain ⟨a,old⟩:=f.loaded w b v m raw N (bounds f List.mem_cons_self) fits data
    obtain ⟨rest,prev⟩:=ih (b.plus w) D (fun f mem=>bounds f (List.mem_cons_of_mem _ mem)) (by rw [eq];omega)
      (fun j lim=>(old j (by omega)).trans (data j lim))
    simp only [pack,Family.rows,rows_append];constructor
    · intro i;refine Fin.cases ?_ (fun j=>?_) i
      · change view E (b.eval v+0*w.eval v) (w.eval v)=_;rw [Nat.zero_mul,Nat.add_zero]
        exact (below_view D E ((b.plus w).eval v) _ _ prev le_rfl).trans a
      · have row_ : b.eval v+(j.val+1)*w.eval v=(b.plus w).eval v+j.val*w.eval v:=by rw [eq,Nat.add_mul];omega
        change view E (b.eval v+(j.val+1)*w.eval v) (w.eval v)=_;rw [row_];exact rest j
    · intro j lim;exact (prev j (by rw [eq];omega)).trans (old j lim)

end Paper7.CircuitLanguages.Preparation.ResidueOperands
#print axioms Paper7.CircuitLanguages.Preparation.ResidueOperands.packed


