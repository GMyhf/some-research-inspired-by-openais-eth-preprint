import Paper7.WordMemoryWitnessCircuit
import Paper7.TruthCNF

/-! Signed-wire CNF equations for the constant, copy and binary instructions
used in the physical processor and memory-circuit encodings. -/
namespace Paper7.WordSimulation.GateClauses
open DefinitionalCNF

abbrev Ref (X : Type) := Literal X

def pos (i : X) : Ref X := (i,true)
def flip (i : Ref X) : Ref X := (i.1,!i.2)
def signed (i : X) (invert : Bool) : Ref X := (i,!invert)
def guard (p : Ref X) (value : Bool) := if value then flip p else p

@[simp] theorem pos_value (v : X → Bool) (i : X) : literalValue v (pos i) = v i := rfl
@[simp] theorem flip_value (v : X → Bool) (i : Ref X) : literalValue v (flip i) = !(literalValue v i) := by
  cases i with
  | mk q s => cases s <;> simp [flip,literalValue]
@[simp] theorem signed_value (v : X → Bool) (i : X) (inv : Bool) :
    literalValue v (signed i inv) = (v i ^^ inv) := by cases inv <;> simp [signed,literalValue]
theorem guard_value (v : X → Bool) (r : Ref X) (f : Bool) :
    literalValue v (guard r f) = decide (literalValue v r ≠ f) := by
  cases f <;> cases h : literalValue v r <;> simp [guard,h]

def constant (o : X) (b : Bool) : CNF X := [[(o,b)]]
def copy (o : X) (s : Ref X) : CNF X := [[flip (pos o),s],[pos o,flip s]]
def binary (o : X) (op : Bool → Bool → Bool) (a b : Ref X) : CNF X :=
  [(false,false),(false,true),(true,false),(true,true)].map (fun p =>
    [guard a p.1,guard b p.2,(o,op p.1 p.2)])

structure Small (f : CNF X) (n : ℕ) : Prop where
  count : f.length ≤ 4*n
  width : ∀ c ∈ f,c.length≤3

theorem constant_spec (v : X → Bool) (o : X) (b : Bool) :
    Holds (constant o b) v ↔ v o = b := by
  cases b <;> cases h : v o <;> simp [constant,Holds,clauseValue,literalValue,h]

theorem copy_spec (v : X → Bool) (o : X) (a : Ref X) :
    Holds (copy o a) v ↔ v o = literalValue v a := by
  simp only [copy,Holds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,clauseValue,List.any_cons,List.any_nil,flip_value,pos_value]
  cases h : v o <;> cases ha : literalValue v a <;> simp

theorem binary_spec (v : X → Bool) (o : X) (op : Bool → Bool → Bool) (a b : Ref X) :
    Holds (binary o op a b) v ↔ v o = op (literalValue v a) (literalValue v b) := by
  have signval (x : Bool) : literalValue v (o,x) = decide (v o=x) := by
    cases x <;> cases ho : v o <;> simp [literalValue,ho]
  simp only [binary,List.map_cons,List.map_nil,Holds,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,clauseValue,List.any_cons,List.any_nil,guard_value,signval]
  cases ha : literalValue v a <;> cases hb : literalValue v b <;> simp

theorem constant_small (o : X) (b : Bool) : Small (constant o b) 1 := by
  constructor <;> simp [constant]

theorem copy_small (o : X) (s : Ref X) : Small (copy o s) 1 := by
  constructor <;> simp [copy]

theorem binary_small (o : X) (op : Bool → Bool → Bool) (a b : Ref X) : Small (binary o op a b) 1 := by
  constructor <;> simp [binary]

theorem empty_small : Small ([] : CNF X) 0 := ⟨le_rfl,by simp⟩

theorem append_small {f g : CNF X} (hf : Small f m) (hg : Small g n) : Small (f++g) (m+n) := by
  refine ⟨?_,fun c hc => (List.mem_append.mp hc).elim (hf.width c) (hg.width c)⟩
  rw [List.length_append,Nat.mul_add]
  exact Nat.add_le_add hf.count hg.count

theorem flat_small (l : List α) (f : α→CNF X) (one : ∀ i, Small (f i) 1) :
    Small (l.flatMap f) l.length := by
  induction l with
  | nil => exact empty_small
  | cons a l ih => simpa [Nat.add_comm] using append_small (one a) ih

theorem flat_holds (l : List α) (f : α→CNF X) (v : X→Bool) :
    Holds (l.flatMap f) v ↔ ∀ i ∈ l,Holds (f i) v := by
  induction l with
  | nil => simp [Holds]
  | cons a l ih => simp [holds_append,ih]

end Paper7.WordSimulation.GateClauses
#print axioms Paper7.WordSimulation.GateClauses.binary_spec
