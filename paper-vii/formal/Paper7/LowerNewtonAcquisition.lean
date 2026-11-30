import Paper7.LowerNewtonOriginalProgram
import Paper7.NewtonDenseAddressArithmetic

/-! Each retained node is encoded for the actual supplied program and is run
once. Its joint result is stored before interpolation. The separate encoder
receipts allow a supplied ambient embedding to charge its own evaluation. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton Paper7.LowerNewton.Enumeration
open Paper7.TreeDescent Paper7.HomogeneousCompilation
open scoped BigOperators

variable {r m p : ℕ} {last : Fin r → ℕ}

structure Call (p m : ℕ) where
  value : Vector (Word p) m
  preparation : ℕ
  execution : ℕ

def collectCalls {I : Type*} (last : Fin r → ℕ) (p : ℕ) (encode : ClosedBox last → Work I)
    (program : I → Work (Vector (Word p) m)) : Vector (Call p m) (rows last p).length :=
  Vector.ofFn fun j =>
    let input := encode (rows last p)[j]
    let result := program input.value
    ⟨result.value,input.operations,result.operations⟩

def source {I : Type*} (encode : ClosedBox last → Work I) (program : I → Work (Vector (Word p) m))
    (x : ClosedBox last) (j : Fin m) := (program (encode x).value).value[j]

def cached (last : Fin r → ℕ) (p : ℕ) (data : Vector (Call p m) (rows last p).length)
    (x : ClosedBox last) (j : Fin m) : Word p :=
  let index := (rows last p).idxOf x
  if h:index<(rows last p).length then data[index].value[j] else 0

theorem cached_call {I : Type*} (encode : ClosedBox last → Work I) (program : I → Work (Vector (Word p) m))
    (i : Fin (rows last p).length) (j : Fin m) :
    cached last p (collectCalls last p encode program) (rows last p)[i] j=source encode program (rows last p)[i] j := by
  have nd := distinct _ (order last p)
  have idx := List.idxOf_getElem nd i.val i.isLt
  simp [cached,Fin.getElem_fin,idx,collectCalls,source]

theorem samples_same {F G : ClosedBox last → Fin m → Word p}
    (equal : ∀i : Fin (rows last p).length, ∀ j, F (rows last p)[i] j=G (rows last p)[i] j) :
    sample F=sample G := by
  let xs := rows last p
  have eq : (fun i : Fin xs.length => (⟨Vector.ofFn (F (restore last (pack xs)[i])),1⟩ : Work (Vector (Word p) m))) =
      (fun i : Fin xs.length => (⟨Vector.ofFn (G (restore last (pack xs)[i])),1⟩ : Work (Vector (Word p) m))) := by
    funext i
    rw [restore_pack xs i]
    exact congrArg (fun h : Fin m→Word p => (⟨Vector.ofFn h,1⟩ : Work _)) (funext (equal i))
  unfold sample table run
  rw [eq]

theorem compiled_same {F G : ClosedBox last → Fin m → Word p}
    (equal : ∀i : Fin (rows last p).length, ∀ j, F (rows last p)[i] j=G (rows last p)[i] j) :
    compiled F=compiled G := by
  have s := samples_same equal
  have rc : coefficientRows F=coefficientRows G := by unfold coefficientRows; rw [s]
  unfold compiled representatives
  rw [rc]

structure Acquired (r m : ℕ) where
  graph : Circuit ℤ (Fin r) (Fin m)
  queries : ℕ
  encoding : ℕ
  execution : ℕ

def acquire {I : Type*} (last : Fin r → ℕ) (p : ℕ) (encode : ClosedBox last → Work I)
    (program : I → Work (Vector (Word p) m)) : Acquired r m :=
  let input := collectCalls last p encode program
  ⟨compiled (cached last p input),input.size,∑ i : Fin (rows last p).length, input[i].preparation,∑ i : Fin (rows last p).length, input[i].execution⟩

theorem charged {I : Type*} (encode : ClosedBox last → Work I) (program : I → Work (Vector (Word p) m)) :
    let output := acquire last p encode program
    output.queries=Fintype.card {x : ClosedBox last // retained p x} ∧
      output.encoding=∑ i : Fin (rows last p).length, (encode (rows last p)[i]).operations ∧
      output.execution=∑ i : Fin (rows last p).length, (program (encode (rows last p)[i]).value).operations := by
  simp [acquire,collectCalls,calls last p]

theorem actual_program {I : Type*} (encode : ClosedBox last → Work I) (program : I → Work (Vector (Word p) m))
    (integralCell : CoordinateGates p (source encode program)) (x : ClosedBox last) (j : Fin m) :
    (acquire last p encode program).graph.evalMap (Int.castRingHom (Word p)) (fun i => (x i).val) j=
      (program (encode x).value).value[j] := by
  change (compiled (cached last p (collectCalls last p encode program))).evalMap _ _ _=source encode program x j
  rw [compiled_same (cached_call encode program)]
  exact original _ integralCell x j

def binaryInput (last : Fin r → ℕ) (x : ClosedBox last) : Work (Vector BitStream.Tape r) :=
  Work.collect fun i => ⟨BitStream.low (last i).size (x i).val [],(last i).size⟩

theorem input_fields (last : Fin r → ℕ) (x : ClosedBox last) (i : Fin r) :
    BitStream.readLow (last i).size (binaryInput last x).value[i]=some ((x i).val,[]) := by
  have fit := (Nat.le_of_lt_succ (x i).isLt).trans_lt (Nat.lt_size_self (last i))
  simpa [binaryInput,Work.collect] using BitStream.low_inverse (last i).size (x i).val fit []

theorem input_cost (last : Fin r → ℕ) (x : ClosedBox last) :
    (binaryInput last x).operations=∑ i,(last i).size := by simp [binaryInput]

end Paper7.LowerNewton.FactorialSupport
#print axioms Paper7.LowerNewton.FactorialSupport.charged
#print axioms Paper7.LowerNewton.FactorialSupport.actual_program
#print axioms Paper7.LowerNewton.FactorialSupport.input_fields
