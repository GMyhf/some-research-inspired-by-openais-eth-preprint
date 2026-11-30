import DiagonalReceiver
import Paper7.AlgebraPermissionLucasDiagonalFee

noncomputable section
namespace Paper7.DiagonalCompose
open CircuitLanguages Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files
open DefinitionalCNF CNFCloning SourceFormula PermissionDiagonalGeometry
  PermissionDiagonalOriginal PermissionDiagonalSource PermissionUniversalAugmentedSize
  PermissionUniversalSoft PermissionUniversalPath
open scoped Classical
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V]
local notation "N" => Fintype.card V
local notation "J" => Fintype.card V+1

def diagonalHeader (F : CNF V) (p H dt : ℕ) (full : Bool) : Header :=
  let G := encode F
  let w := sourceWidth G J p H dt
  ⟨w, N+2, k₀ G J,
    (if full then PermissionDiagonalProbe.exterior G J w+b₃ G J w else b₃ G J w),
    b₅ G J, 0, old G, N⟩

def diagonalWord (F : CNF V) (r p H dt : ℕ) (full : Bool) :
    FinitePrecision.Word (diagonalHeader F p H dt full).p :=
  let G := encode F
  let w := sourceWidth G J p H dt
  if full then PermissionDiagonalProbe.probe G J w else word G J w r

def diagonalCountBits (F : CNF V) : List Bool :=
  BitStream.low (N+1) (Fintype.card {x : V → Bool // Holds F x}) []

theorem reader_value (F : CNF V) (r p H dt : ℕ) (full : Bool)
    (f : Input → Input) (reads : PermissionLucasPort.Reads f) :
    Fields.bits (f ((diagonalHeader F p H dt full).arg (diagonalWord F r p H dt full))) =
      diagonalCountBits F := by
  cases full
  · simpa only [diagonalHeader, diagonalWord, Header.arg, diagonalCountBits, Bool.false_eq_true, if_false]
      using PermissionLucasDiagonal.child F f reads r p H dt
  · simpa only [diagonalHeader, diagonalWord, Header.arg, diagonalCountBits, if_true]
      using PermissionLucasDiagonal.probe F f reads p H dt

omit [DecidableEq V] in
theorem reader_file_fee (F : CNF V) (r p H dt : ℕ) (full : Bool) :
    let a := diagonalHeader F p H dt full
    (a.arg (diagonalWord F r p H dt full)).1 ≤ (72*a.p+2*N+2)*8 := by
  exact PermissionLucasDiagonalFee.fee (encode F) J N p H dt (diagonalWord F r p H dt full) full

theorem diagonal_from_source {α : Type u}
    (F : α → CNF V) (r p H dt : α → ℕ) (full : α → Bool)
    (raw query : α → List Bool)
    (front : Prints raw query)
    (header : Prints raw (fun i => (diagonalHeader (F i) (p i) (H i) (dt i) (full i)).bytes))
    (D : Decider) (o : Fin D.k) :
    ∃Z : Decider, ∃z : Fin Z.k, ∃C e : ℕ, ∀i t W,
    let a := diagonalHeader (F i) (p i) (H i) (dt i) (full i)
    let x := diagonalWord (F i) (r i) (p i) (H i) (dt i) (full i)
    let reply := NativeBinary.encode a.p x
    FileCall.Returns D o (Fields.word (query i)) (Fields.word reply) t W →
    let P := C*((raw i).length+reply.length+1)^e
    ∃u ≤ P+t, FileCall.Returns Z z (Fields.word (raw i)) (Fields.word (diagonalCountBits (F i))) u (P+W) := by
  let a := fun i => diagonalHeader (F i) (p i) (H i) (dt i) (full i)
  let x := fun i => diagonalWord (F i) (r i) (p i) (H i) (dt i) (full i)
  obtain ⟨Z,z,C,e,run_⟩ := from_source raw query (fun i => diagonalCountBits (F i)) a x front header D o
  exact ⟨Z,z,C,e,fun i t W ret => run_ i t W ret (reader_value (F i) (r i) (p i) (H i) (dt i) (full i))⟩

theorem counted_execution {α : Type u}
    (F : α → CNF V) (r p H dt : α → ℕ) (full : α → Bool)
    (raw query : α → List Bool)
    (front : Prints raw query)
    (header : Prints raw (fun i => (diagonalHeader (F i) (p i) (H i) (dt i) (full i)).bytes))
    (D : Decider) (o : Fin D.k) (T W : α → ℕ)
    (backend : ∀i, ∃t ≤ T i,
       let a := diagonalHeader (F i) (p i) (H i) (dt i) (full i)
       FileCall.Returns D o (Fields.word (query i))
         (Fields.word (NativeBinary.encode a.p (diagonalWord (F i) (r i) (p i) (H i) (dt i) (full i))))
         t (W i)) :
    ∃Z : Decider, ∃z : Fin Z.k, ∃C e : ℕ, ∀i,
    let a := diagonalHeader (F i) (p i) (H i) (dt i) (full i)
    let P := C*((raw i).length+a.p+1)^e
    ∃u ≤ P+T i, FileCall.Returns Z z (Fields.word (raw i)) (Fields.word (diagonalCountBits (F i))) u (P+W i) := by
  obtain ⟨Z,z,C,e,run_⟩ := diagonal_from_source F r p H dt full raw query front header D o
  refine ⟨Z,z,C,e,?_⟩
  intro i
  obtain ⟨t,ht,back⟩ := backend i
  obtain ⟨s,hs,done_⟩ := run_ i t (W i) back
  have len : (NativeBinary.encode (diagonalHeader (F i) (p i) (H i) (dt i) (full i)).p
      (diagonalWord (F i) (r i) (p i) (H i) (dt i) (full i))).length =
        (diagonalHeader (F i) (p i) (H i) (dt i) (full i)).p := NativeBinary.encode_length _
  simp only [len] at hs done_
  exact ⟨s,hs.trans (Nat.add_le_add_left ht _),done_⟩


/-- Single frontend print of query and escaped header, then a real native
callback, then the fixed Lucas reader. No scalar reply appears among inputs
to the resulting machine. Bounds are in emitted physical-file lengths. -/
theorem counted_joint_execution {α : Type u}
    (F : α → CNF V) (r p H dt : α → ℕ) (full : α → Bool)
    (raw query : α → List Bool)
    (front : Prints raw (fun i => pair (query i)
      (diagonalHeader (F i) (p i) (H i) (dt i) (full i)).bytes))
    (D : Decider) (o : Fin D.k) (T W : α → ℕ)
    (backend : ∀i, ∃t ≤ T i,
      let a := diagonalHeader (F i) (p i) (H i) (dt i) (full i)
      FileCall.Returns D o (Fields.word (query i))
        (Fields.word (NativeBinary.encode a.p (diagonalWord (F i) (r i) (p i) (H i) (dt i) (full i))))
        t (W i)) :
    ∃Z : Decider, ∃z : Fin Z.k, ∃A b C e : ℕ, ∀i,
    let a := diagonalHeader (F i) (p i) (H i) (dt i) (full i)
    let P := A*((raw i).length+1)^b
    let Q := C*((pair (query i) a.bytes).length+a.p+1)^e
    ∃u ≤ P+1+Q+T i,
      FileCall.Returns Z z (Fields.word (raw i)) (Fields.word (diagonalCountBits (F i))) u (max P (Q+W i)) := by
  let a := fun i => diagonalHeader (F i) (p i) (H i) (dt i) (full i)
  let x := fun i => diagonalWord (F i) (r i) (p i) (H i) (dt i) (full i)
  obtain ⟨Z,z,A,b,C,e,run_⟩ :=
    from_joint_frontend raw query (fun i => diagonalCountBits (F i)) a x front D o
  refine ⟨Z,z,A,b,C,e,?_⟩
  intro i
  obtain ⟨t,ht,returned⟩ := backend i
  obtain ⟨u,hu,done_⟩ := run_ i t (W i) returned
    (reader_value (F i) (r i) (p i) (H i) (dt i) (full i))
  have len : (NativeBinary.encode (a i).p (x i)).length = (a i).p :=
    NativeBinary.encode_length _
  simp only [len] at hu done_
  exact ⟨u,hu.trans (Nat.add_le_add_left ht _),done_⟩

#print axioms reader_value
#print axioms reader_file_fee
#print axioms diagonal_from_source
#print axioms counted_execution
#print axioms counted_joint_execution
end Paper7.DiagonalCompose
