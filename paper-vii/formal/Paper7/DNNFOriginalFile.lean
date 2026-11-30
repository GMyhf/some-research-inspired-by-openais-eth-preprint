import Paper7.DNNFOriginalPruning
import Paper7.FinitePrecisionBitStream

/-! Binary output for the original shared gates. The decoder reconstructs
the root and both ordered child references at each branch. Variable labels
use the supplied indexing of the input. -/
namespace Paper7.DNNF.OrdinaryFile
open BitStream
variable {V W : Type} {g m : ℕ}

def gateFields (V I : Type) : Gate V I ≃ Bool ⊕ ((V × Bool) ⊕ (Bool × (I × I))) where
  toFun
    | .const b => .inl b
    | .lit a b => .inr (.inl (a,b))
    | .branch op f => .inr (.inr (op,f false,f true))
  invFun
    | .inl b => .const b
    | .inr (.inl (a,b)) => .lit a b
    | .inr (.inr (op,l,r)) => .branch op (fun b => if b then r else l)
  left_inv t := by
    cases t with
    | const | lit => rfl
    | branch op f =>
      apply congrArg (Gate.branch op)
      funext b
      cases b <;> rfl
  right_inv t := by rcases t with b | ⟨v,b⟩ | ⟨op,l,r⟩ <;> rfl

def gate (a : Codec V) (n : ℕ) : Codec (Gate V (Fin n)) :=
  (Codec.flag.either ((a.pair .flag).either (Codec.flag.pair ((address n).pair (address n))))).via
    (gateFields V (Fin n))

abbrev Rows (V : Type) (n : ℕ) := (i : Fin n) → Gate V (Fin i.val)

def noRows (V : Type) : Rows V 0 ≃ Unit where
  toFun _ := ()
  invFun _ i := Fin.elim0 i
  left_inv _ := funext (fun i => Fin.elim0 i)
  right_inv _ := rfl

/-- A decoded lookup makes one bound comparison before selecting a row. -/
def extendRows (f : Rows V g) (last : Gate V (Fin g)) (i : Fin (g+1)) : Gate V (Fin i.val) :=
  if h : i.val < g then f ⟨i.val,h⟩
  else cast (congrArg (fun k => Gate V (Fin k)) (show g = i.val by have := i.isLt; omega)) last

def splitLast (V : Type) (n : ℕ) : Rows V (n+1) ≃ Rows V n × Gate V (Fin n) where
  toFun f := (fun i => f i.castSucc, f (Fin.last n))
  invFun p := extendRows p.1 p.2
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [extendRows]
  right_inv p := by
    rcases p with ⟨f,t⟩
    apply Prod.ext
    · funext j
      simp [extendRows]
    · simp [extendRows]

def records (a : Codec V) : (n : ℕ) → Codec (Rows V n)
  | 0 => Codec.unit.via (noRows V)
  | n+1 => ((records a n).pair (gate a n)).via (splitLast V n)

def dagFields (V : Type) (n : ℕ) : DAG V n ≃ Rows V n × Fin n where
  toFun D := (D.node,D.root)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def dag (a : Codec V) (n : ℕ) : Codec (DAG V n) :=
  ((records a n).pair (address n)).via (dagFields V n)

def file (a : Codec V) : Codec ((n : ℕ) × DAG V n) := header.sigma (dag a)

theorem gate_bound (a : Codec V) (A : ℕ) (price : ∀ v, a.size v ≤ A)
    (n : ℕ) (t : Gate V (Fin n)) :
    (gate a n).size t ≤ 3 + A + 2 * addressWidth n := by
  cases t with
  | const b =>
    change 1+1 ≤ _
    omega
  | lit v b =>
    change a.size v + 1 + 1 + 1 ≤ _
    have h := price v
    omega
  | branch op f =>
    change 1+(addressWidth n+addressWidth n)+1+1 ≤ _
    omega

theorem records_bound (a : Codec V) (A : ℕ) (price : ∀ v, a.size v ≤ A)
    (n : ℕ) (f : Rows V n) :
    (records a n).size f ≤ n * (3 + A + 2 * addressWidth n) := by
  induction n with
  | zero => change 0 ≤ 0 * _; simp
  | succ n ih =>
    change (records a n).size (fun i => f i.castSucc) + (gate a n).size (f (Fin.last n)) ≤ _
    have small := Nat.add_le_add (ih (fun i => f i.castSucc)) (gate_bound a A price n (f (Fin.last n)))
    have widen : addressWidth n ≤ addressWidth (n+1) := width_mono (Nat.le_succ n)
    rw [Nat.succ_mul] at ⊢
    have row : 3 + A + 2 * addressWidth n ≤ 3 + A + 2 * addressWidth (n+1) := by omega
    exact small.trans (Nat.add_le_add (Nat.mul_le_mul_left n row) row)

def bitsBound (g A : ℕ) := 2 * addressWidth (g+1) + 1 +
  g * (3 + A + 2 * addressWidth g) + addressWidth g

theorem round_trip (a : Codec V) (A : ℕ) (price : ∀ v, a.size v ≤ A) (D : DAG V g) :
    let tape := (file a).bits ⟨g,D⟩
    (file a).parse tape = some (⟨g,D⟩,[]) ∧ tape.length ≤ bitsBound g A := by
  refine ⟨(file a).parse_bits _, ?_⟩
  rw [Codec.bit_length]
  change 2 * addressWidth (g+1) + 1 + ((records a g).size D.node + addressWidth g) ≤ _
  have h := records_bound a A price g D.node
  unfold bitsBound
  omega

end Paper7.DNNF.OrdinaryFile

namespace Paper7.DNNF.OrdinaryTree.Tree
open DefinitionalCNF OrdinaryScan OrdinaryFile BitStream
variable {V W : Type} [DecidableEq V] [DecidableEq W] {m : ℕ}

theorem projected_cnf_file (e : V ≃ Fin m) (t : Tree (V ⊕ W)) (F : CNF (V ⊕ W))
    (w : ℕ) (conn : t.connected) (width : t.bounded w) (cover : t.primal F)
    (uniq : ∀ (x : V → Bool) (y z : W → Bool), Holds F (Sum.elim x y) →
      Holds F (Sum.elim x z) → y = z) :
    ∃ (g : ℕ) (P : DAG V g) (tape : Tape), g ≤ t.size * (w+3) * 2^w * 5 ∧
      (file ((address m).via e)).parse tape = some (⟨g,P⟩,[]) ∧
      tape.length ≤ bitsBound g (addressWidth m) ∧ P.Decomp ∧ P.Deterministic ∧
      ∀ x, P.sem x P.root ↔ ∃ y : W → Bool, Holds F (Sum.elim x y) := by
  obtain ⟨g,D,size,_,dec,det,_,eq⟩ := t.cnf_pruned F w conn width cover uniq
  let a := (address m).via e
  let P := projected D
  have out := round_trip a (addressWidth m) (fun _ => le_rfl) P
  exact ⟨g,P,(file a).bits ⟨g,P⟩,size,out.1,out.2,dec,det,eq⟩

end Paper7.DNNF.OrdinaryTree.Tree

#print axioms Paper7.DNNF.OrdinaryFile.records_bound
#print axioms Paper7.DNNF.OrdinaryFile.round_trip
#print axioms Paper7.DNNF.OrdinaryTree.Tree.projected_cnf_file
