import Paper7.NewtonDenseVectorTrace
import Paper7.NewtonDenseStripTotal

/-! The emitted DAG closes over the one materialized coefficient tensor and
one suffix-stride bank. Its monomial input indices are obtained from the
measured, binary mixed-radix decoder. -/

namespace Paper7.DenseNewton.AddressArithmetic

open Paper7.FinitePrecision Paper7.TreeDescent Paper7.HomogeneousCompilation
open scoped BigOperators

def parsePoint : (ns : List ℕ) → List ℕ → Option (Point ns)
  | [],[] => some ()
  | n::ns,k::ks => if h : k<n then (parsePoint ns ks).map (fun t => (⟨k,h⟩,t)) else none
  | _,_ => none

theorem parse_coordinates (ns : List ℕ) (k : Point ns) :
    parsePoint ns (coordinates ns k)=some k := by
  induction ns with
  | nil => cases k; rfl
  | cons n ns ih => rcases k with ⟨a,t⟩; simp [coordinates,parsePoint,a.isLt,ih]

theorem shape_positive (r : ℕ) (n : Fin r → ℕ) (pos : ∀i,0<n i) : Traffic.Positive (shape r n) := by
  induction r with
  | zero => simp [Traffic.Positive,shape]
  | succ r ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · exact h ▸ pos 0
    · exact ih (fun i => n i.succ) (fun i=>pos i.succ) a h

def typedNode (w r : ℕ) (n : Fin r → ℕ) (bank : List ℕ) (i : Fin (shape r n).prod) : Box n :=
  match parsePoint (shape r n) (decode w bank i.val).value with
  | some k => address r n k
  | none => node r n i

def build (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p) :=
  let ns := shape r n
  let w := width (a+p) n
  let bank := (strides w ns).value.2
  let values := (coefficients r n p a f).table
  let b := fun k => ((entry ns values ((address r n).symm k)).val : ℤ)
  Circuit.seq (panels r n) ((sumExpr ns.prod (fun i => termExpr r n b (typedNode w r n bank i))).compile)

theorem built (r : ℕ) (n : Fin r → ℕ) (pos : ∀i,0<n i) (p a : ℕ) (f : Box n → Word p) :
    build r n p a f=numerator r n (integerCoefficients r n p a f) := by
  let ns := shape r n
  let w := width (a+p) n
  have small : ns.prod<2^w := by rw [(shape_size r n).1]; exact volume_fits n _
  have index_eq (i : Fin ns.prod) : typedNode w r n (strides w ns).value.2 i = node r n i := by
    unfold typedNode
    rw [unrank w ns (shape_positive r n pos) small i,parse_coordinates]
    rfl
  unfold build numerator
  simp only [←index_eq]
  rfl

end Paper7.DenseNewton.AddressArithmetic
#print axioms Paper7.DenseNewton.AddressArithmetic.built
