import Paper7.CircuitBlocksPairValue
import Paper7.CircuitBlocksRate

/-! Apply constant propagation to every original pair gate. Every
remaining pair of free inputs is still a direct AND and every one
of those registers is still aggregated by a genuine XOR gate. -/

namespace Paper7.CircuitBlocks.Pairs
open SharedCircuit CircuitEncoding

inductive Reduced (k : ℕ) where
  | zero
  | flip
  | input (i : Fin k)
  | pair (i j : Fin k)

def reducePair : Bool⊕Fin k→Bool⊕Fin k→Reduced k
  | .inl false,_ => .zero
  | _,.inl false => .zero
  | .inl true,.inl true => .flip
  | .inl true,.inr j => .input j
  | .inr i,.inl true => .input i
  | .inr i,.inr j => .pair i j

def Reduced.value (x : Fin k→Bool) : Reduced k→Bool
  | .zero => false
  | .flip => true
  | .input i => x i
  | .pair i j => x i && x j

theorem reducePair_value (x : Fin k→Bool) (a b : Bool⊕Fin k) :
    (reducePair a b).value x=(Sum.elim id x a && Sum.elim id x b) := by
  rcases a with (_|_)|i <;> rcases b with (_|_)|j <;> simp [reducePair,Reduced.value]

def emit (c : Circuit (Fin k)) : Reduced k→Circuit (Fin k)
  | .zero => c
  | .flip => ⟨c.gates+1,c.table.push (.unary (!·) c.output),.inr 0⟩
  | .input i => ⟨c.gates+1,c.table.push (.binary Bool.xor (.inl i) c.output),.inr 0⟩
  | .pair i j =>
    let p := c.table.push (.binary (·&&·) (.inl i) (.inl j))
    ⟨c.gates+2,p.push (.binary Bool.xor (.inr 0) (lift c.output)),.inr 0⟩

theorem emit_value (c : Circuit (Fin k)) (t : Reduced k) (x : Fin k→Bool) :
    (emit c t).eval x=Bool.xor (t.value x) (c.eval x) := by
  cases t with
  | zero => simp [emit,Reduced.value]
  | flip => change (!(c.eval x))=Bool.xor true (c.eval x); cases c.eval x <;> rfl
  | input => rfl
  | pair i j =>
    have old := env_lift c.table (.binary (·&&·) (.inl i) (.inl j)) x c.output
    exact congrArg (Bool.xor (x i && x j)) old

def build : List (Reduced k)→Circuit (Fin k)
  | [] => ⟨1,.push .empty (.constant false),.inr 0⟩
  | t::ts => emit (build ts) t

theorem build_value (ts : List (Reduced k)) (x : Fin k→Bool) :
    (build ts).eval x=parity (ts.map (Reduced.value x)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [build,emit_value,ih]; rfl

abbrev Has (p : Program (Op (Fin k)) n) (i j : Fin k) := ∃h,i∈direct p h ∧ j∈direct p h

theorem emit_keeps (c : Circuit (Fin k)) (t : Reduced k) (i j : Fin k) (survives : Has c.table i j) :
    Has (emit c t).table i j := by
  obtain ⟨g,left,right⟩ := survives
  cases t with
  | zero => exact ⟨g,left,right⟩
  | flip => exact ⟨g.succ,left,right⟩
  | input => exact ⟨g.succ,left,right⟩
  | pair => exact ⟨g.succ.succ,left,right⟩

theorem build_contains (ts : List (Reduced k)) (i j : Fin k) (mem : Reduced.pair i j∈ts) :
    Has (build ts).table i j := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst t
      refine ⟨(0 : Fin ((build ts).gates+1)).succ,?_⟩
      change i∈[i,j] ∧ j∈[i,j]
      simp
    · exact emit_keeps _ _ _ _ (ih h)

def fixed (tag : Fin w→Bool⊕Fin k) := build ((list w).map (fun ij => reducePair (tag ij.1) (tag ij.2)))

theorem fixed_value (tag : Fin w→Bool⊕Fin k) (x : Fin k→Bool) :
    (fixed tag).eval x=(circuit w).eval (Sum.elim id x ∘ tag) := by
  rw [fixed,build_value,circuit,aggregate_value]
  simp [List.map_map,Function.comp_def,reducePair_value]

theorem fixed_pairs (tag : Fin w→Bool⊕Fin k) (free : Fin k ↪o Fin w) (present : ∀i,tag (free i)=.inr i) :
    AllPairs (fixed tag).table := by
  intro i j lt
  apply build_contains
  apply List.mem_map.mpr
  exact ⟨(free i,free j),(list_mem w _ _).mpr (free.strictMono lt),by simp [present,reducePair]⟩

theorem fixed_bound {B E : Type} [Fintype B] [DecidableEq B] [Fintype E]
    (tag : Fin w→Bool⊕Fin k) (free : Fin k ↪o Fin w) (present : ∀i,tag (free i)=.inr i)
    (L : Layout k (fixed tag).gates B E) (legal : Respects L (fixed tag).table)
    (h delta : ℕ) (privateCap : ∀b,(L.privateNames b).card≤h) (degree : ∀b,(L.slots b).card≤delta) :
    k*(k-1-h)≤2*delta*(k+Fintype.card E) :=
  L.pair_bound _ (fixed_pairs tag free present) legal h delta privateCap degree

end Paper7.CircuitBlocks.Pairs
#print axioms Paper7.CircuitBlocks.Pairs.fixed_pairs
#print axioms Paper7.CircuitBlocks.Pairs.fixed_bound
