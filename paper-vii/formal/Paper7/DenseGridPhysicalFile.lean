import Paper7.DenseSquareEncoding
import Paper7.CircuitEncodingFields

/-! A fully explicit binary incidence file. Each binary wire records its
two numbered vertices and its two local port ordinals. The two dense
numeric banks contain one p-bit word for every expanded local Boolean
assignment. Precision, inset, grid side and binary width are public
self-delimiting header fields. -/
noncomputable section
namespace Paper7.DenseGridPrice.Physical
open ProductContraction Grid DenseBinarySource CircuitEncoding.Code
open scoped BigOperators

abbrev Wire (n w : ℕ) := Edge n × Fin w
abbrev black (n w : ℕ) := copies w (Checkerboard.graph n).left
abbrev white (n w : ℕ) := copies w (Checkerboard.graph n).right
abbrev Keys (n w : ℕ) := RawPair (black n w) (white n w) Bool

def blocks {A : Type} [Fintype A] (k : ℕ) (value : A→ℕ) : List Bool :=
  (List.finRange (Fintype.card A)).flatMap (fun i=>field k (value ((Fintype.equivFin A).symm i)))
theorem blocks_length {A : Type} [Fintype A] (k : ℕ) (value : A→ℕ) :
    (blocks k value).length=Fintype.card A*k := by
  rw [blocks,List.length_flatMap,←List.ofFn_eq_map,Fin.sum_ofFn];simp [field_length]

def D (n : ℕ) := (n+1)^2
def M (n w : ℕ) := w*(2*n*(n+1))
def width (n w : ℕ) := Nat.clog 2 (D n+M n w+2)
def header (n w p b : ℕ) := ([n,w,p,b] : List ℕ).flatMap (fun k=>List.replicate k true++[false])
def incidence (n w : ℕ) : List Bool :=
  let k:=width n w
  let port {A : Type} [Fintype A] [DecidableEq A] (f : Wire n w→A) (j : Wire n w) :=
    (Fintype.equivFin (Ports f (f j)) ⟨j,rfl⟩).val
  blocks k (fun j:Wire n w=>(Fintype.equivFin (Vertex n) ((black n w j).val)).val)++
  blocks k (port (black n w))++
  blocks k (fun j:Wire n w=>(Fintype.equivFin (Vertex n) ((white n w j).val)).val)++
  blocks k (port (white n w))

def banks {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (w p : ℕ) (f : E→V)
    (value : Raw (copies w f) Bool→FinitePrecision.Word p) : List Bool :=
  (List.finRange (Fintype.card V)).flatMap (fun i=>
    let v:=(Fintype.equivFin V).symm i
    let k:=Fintype.card (Ports (copies w f) v)
    blocks p (fun j:Fin (2^k)=>(value ⟨v,fun u=>j.val.testBit ((Fintype.equivFin (Ports (copies w f) v)) u).val⟩).val))

theorem banks_length {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (w p : ℕ) (f : E→V)
    (value : Raw (copies w f) Bool→FinitePrecision.Word p) :
    (banks w p f value).length=sideLength f (2^w)*p := by
  rw [banks,List.length_flatMap,←List.ofFn_eq_map,Fin.sum_ofFn]
  simp only [blocks_length,Fintype.card_fin,DenseBinarySource.arity,pow_mul]
  rw [←Finset.sum_mul]
  congr 1
  exact (Fintype.equivFin V).symm.sum_comp (fun v=>(2^w)^Fintype.card (Ports f v))

def file (n w p b : ℕ) (value : Keys n w→FinitePrecision.Word p) : List Bool :=
  header n w p b++incidence n w++banks w p (Checkerboard.graph n).left (value ∘ Sum.inl)++
    banks w p (Checkerboard.graph n).right (value ∘ Sum.inr)

theorem length_file (n w p b : ℕ) (value : Keys n w→FinitePrecision.Word p) :
    (file n w p b value).length=n+w+p+b+4+4*M n w*width n w+entries n (2^w)*p := by
  have count : Fintype.card (Wire n w)=M n w:=by
    simp only [Wire,Grid.Edge,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,M];ring
  simp only [file,header,incidence,List.length_append,List.flatMap_cons,List.flatMap_nil,List.length_cons,
    List.length_nil,List.length_replicate,blocks_length,count,banks_length,entries]
  ring

theorem values_fit (n w p b : ℕ) (hn : 0<n) (hp : 0<p) (value : Keys n w→FinitePrecision.Word p) :
    2^(2*w)≤(file n w p b value).length := by
  rw [length_file]
  have bound := (dimensions n w hn).1
  have extra := Nat.le_mul_of_pos_right (entries n (2^w)) hp
  omega

end Paper7.DenseGridPrice.Physical
#print axioms Paper7.DenseGridPrice.Physical.length_file
#print axioms Paper7.DenseGridPrice.Physical.values_fit
