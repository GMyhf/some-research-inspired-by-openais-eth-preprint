import Paper7.CircuitOracleQuerySegments
import Paper7.WordMultiTapeUniformTableau
import Paper7.NativeBooleanBinaryCode
import Paper7.CircuitOracleUnaryVerifier

namespace Paper7.CircuitLanguages.Relativized.UnaryUP
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree QuerySegments ReductionLanguages
open NativeBoolean.BinaryCode

def width (e n : ℕ):=(n+1)^e
def mass (e n : ℕ):=n+1+n+width e n
def size_ (e : ℕ) (n : Term d):=(n.plus (.constant 1)).plus n |>.plus (UniformTableau.Fixed.power (n.plus (.constant 1)) e)
def offset (n : Term d):=(n.plus (.constant 1)).plus n
def exponent (e : ℕ) (n : Term d):=UniformTableau.Fixed.power n e
def tailStart (e : ℕ) (n : Term d):=(offset n).plus (exponent e n)
def remainder (e : ℕ) (n : Term d):=(exponent e (n.plus (.constant 1))).minus (exponent e n)
def error (e : ℕ) (n : Term d):Formula d:=.any (remainder e n) (.bit ((tailStart e n).up.plus (.var (Fin.last d))))
def guard_ (e : ℕ) (N n : Term d):Formula d:=.branch N (size_ e n) (Formula.same false (error e n)) (.fixed false)
def parts (e : ℕ) (n : Term d):List (Part d):=
  let tag:=Fields.natField e
  [.lit [false],.fill true ((.constant tag.length : Term d).plus n),.lit [false],.lit tag,
    .slice (n.plus (.constant 1)) n,.slice (offset n) (exponent e n)]

theorem mass_inj (e : ℕ):Function.Injective (mass e):=by
  apply StrictMono.injective
  intro i j lt
  have p:(i+1)^e≤(j+1)^e:=Nat.pow_le_pow_left (by omega) e
  unfold mass width;omega

theorem size_value (e : ℕ) (n : Term d) (v : Fin d→ℕ):(size_ e n).eval v=mass e (n.eval v):=by
  simp only [size_,Term.plus,Term.eval,Bin.eval,UniformTableau.Fixed.power_value,mass,width]

theorem checked (e : ℕ) (N n : Term d) (v : Fin d→ℕ) (m : ℤ→Bool):
    (guard_ e N n).value v m=true ↔ N.eval v=mass e (n.eval v) ∧
      ∀j<width e (n.eval v)-(n.eval v)^e,m (((n.eval v)+1+(n.eval v)+(n.eval v)^e+j:ℕ):ℤ)=false:=by
  rw [guard_,UniformTableau.branch_value,size_value]
  by_cases equal:N.eval v=mass e (n.eval v)
  · rw [if_pos equal];simp only [equal,true_and,Formula.same_value,decide_eq_true_eq]
    rw [error,Formula.any_value,List.any_eq_false]
    simp only [List.mem_range,remainder,exponent,Term.minus,Term.eval,Bin.eval,UniformTableau.Fixed.power_value,
      Formula.value,Formula.tree,Expr.value,tailStart,offset,Term.plus,Term.lifted,extend,Fin.lastCases_last,width]
    simp only [Bool.not_eq_true]
  · rw [if_neg equal];simp only [equal,false_and];change (false=true) ↔ False;decide

theorem slice_file (p n : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (f : Fin W→Bool) (size:n.eval v=W)
    (at_:∀i : Fin W,m ((p.eval v+i.val:ℕ):ℤ)=f i):(Part.slice p n).word v m=List.ofFn f:=by
  apply List.ext_getElem
  · simp only [Part.word,List.length_ofFn,size]
  · intro i h h';simp only [Part.word,List.getElem_ofFn]
    exact at_ ⟨i,by simpa only [List.length_ofFn] using h'⟩

theorem true_word (e : ℕ) (n : Term d) (v : Fin d→ℕ) (x : Input) (y : Fin (width e x.1)→Bool) (eq:n.eval v=x.1):
    let fit:x.1^e≤width e x.1:=Nat.pow_le_pow_left (Nat.le_succ _) _
    (parts e n).flatMap (Part.word v (rawPair x y))=raw (Fields.natField e++Fields.bits x)
      (List.ofFn (fun i : Fin (x.1^e)=>y (Fin.castLE fit i))):=by
  let fit:x.1^e≤width e x.1:=Nat.pow_le_pow_left (Nat.le_succ _) _
  have a:=slice_file (n.plus (.constant 1)) n v (rawPair x y) x.2 eq (by
    intro i;simp only [Term.plus,Term.eval,Bin.eval,eq];exact pair_public x y i)
  have b:=slice_file (offset n) (exponent e n) v (rawPair x y) (fun i : Fin (x.1^e)=>y (Fin.castLE fit i))
    (by simp only [exponent,UniformTableau.Fixed.power_value,eq]) (by
      intro i;simp only [offset,Term.plus,Term.eval,Bin.eval,eq];exact pair_choice x y (Fin.castLE fit i))
  simp only [parts,List.flatMap_cons,List.flatMap_nil]
  rw [a,b]
  simp only [Part.word,Term.plus,Term.eval,Bin.eval,eq,
    raw,header,Fields.unary,Fields.bits,List.length_append,List.length_ofFn,List.cons_append,List.append_assoc,
    List.nil_append,List.append_nil]

end Paper7.CircuitLanguages.Relativized.UnaryUP
#print axioms Paper7.CircuitLanguages.Relativized.UnaryUP.true_word


