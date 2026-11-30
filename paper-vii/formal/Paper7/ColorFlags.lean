import Paper7.BooleanPrefix
import Paper7.TruthCollections
import Paper7.ColorPrefixCost

/-! One shared decoder per actual edge and one uniquely owned true flag
per local table entry. The complete body is an ordinary Boolean DAG. -/

namespace Paper7.ColorFlags

open SharedCircuit TruthComposition TruthCollections
open scoped BigOperators Classical

variable {E V : Type} [Fintype E] [Fintype V]

abbrev Word (b : ℕ) := Fin b → Bool
abbrev Input (E : Type) (b : ℕ) := E × Fin b
abbrev Raw (d : V → ℕ) (q : ℕ) := Σ v : V, Fin (d v) → Fin q

def edgeBlock (b : ℕ) (e : E) : Multi (Input E b) (Word b) :=
  let p := BooleanPrefix.build b (fun j => (e,j))
  ⟨p.length,p.body,p.out⟩

noncomputable def prefixes (E : Type) [Fintype E] (b : ℕ) : Multi (Input E b) (E × Word b) :=
  let t := bundle (Fintype.card E) (fun i => edgeBlock b ((Fintype.equivFin E).symm i))
  ⟨t.length,t.body,fun a => t.out (Fintype.equivFin E a.1,a.2)⟩

theorem prefixes_value (b : ℕ) (x : Input E b → Bool) (e : E) (a : Word b) :
    (prefixes E b).body.run (TruthCNF.Gate.value x) ((prefixes E b).out (e,a))=true ↔
      a=(fun j => x (e,j)) := by
  unfold prefixes
  rw [bundle_value]
  dsimp only [edgeBlock]
  rw [Equiv.symm_apply_apply]
  exact BooleanPrefix.correct b (fun j => (e,j)) x a

theorem prefixes_cost (b : ℕ) :
    (prefixes E b).length≤Fintype.card E*(2^(b+1)+2*b) := by
  unfold prefixes
  rw [bundle_length]
  calc
    _≤∑ _i : Fin (Fintype.card E), (2^(b+1)+2*b) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := BooleanPrefix.length b (fun j => ((Fintype.equivFin E).symm i,j))
      change (BooleanPrefix.build b _).length≤_
      omega
    _=_ := by simp

def tupleCircuit {n : ℕ} (d : ℕ) (ref : Fin d → Fin n) : Circuit ((Input E b) ⊕ Fin n) :=
  all (List.ofFn fun i : Fin d =>
    (⟨1,.push .empty (.input (.inr (ref i))),0⟩ : Circuit ((Input E b) ⊕ Fin n)))

omit [Fintype E] in
theorem tuple_cost {n b : ℕ} (d : ℕ) (ref : Fin d → Fin n) :
    (tupleCircuit (E:=E) (b:=b) d ref).length=2*d+1 := by
  simp [tupleCircuit,all_length,List.sum_ofFn]
  omega

omit [Fintype E] in
theorem tuple_value {n b : ℕ} (d : ℕ) (ref : Fin d → Fin n) (x : Input E b → Bool) (w : Fin n → Bool) :
    (tupleCircuit d ref).eval (Sum.elim x w)=true ↔ ∀ i, w (ref i)=true := by
  rw [tupleCircuit,all_eval]
  simp [Circuit.eval,Program.run,TruthCNF.Gate.value]

variable (d : V → ℕ) (port : ∀ v, Fin (d v) → E) {q b : ℕ} (code : Fin q → Word b)

noncomputable def tuples : Macros (Input E b) (prefixes E b).length (Fintype.card (Raw d q)) :=
  macros (prefixes E b).body (Fintype.card (Raw d q)) (fun j =>
    let t := (Fintype.equivFin (Raw d q)).symm j
    tupleCircuit (d t.1) (fun i => (prefixes E b).out (port t.1 i,code (t.2 i))))

structure Compiled (E : Type) (d : V → ℕ) (q b : ℕ) where
  length : ℕ
  body : Program (TruthCNF.Gate (Input E b)) length
  wordFlag : E × Word b → Fin length
  tableFlag : Raw d q → Fin length

noncomputable def compile : Compiled E d q b :=
  let p := tuples d port code
  let t := TruthParallel.emit p.body (Fintype.card (Raw d q)) (fun j =>
    .binary (fun a _ => a) (p.out j) (p.out j))
  ⟨t.length,t.body,fun a => t.old (p.old ((prefixes E b).out a)),
    fun a => t.fresh (Fintype.equivFin (Raw d q) a)⟩

theorem word_value (x : Input E b → Bool) (e : E) (a : Word b) :
    (compile d port code).body.run (TruthCNF.Gate.value x) ((compile d port code).wordFlag (e,a))=true ↔
      a=(fun j => x (e,j)) := by
  unfold compile
  rw [(TruthParallel.correct ..).1]
  unfold tuples
  rw [(macros_value ..).1]
  exact prefixes_value b x e a

theorem tuple_value_actual (x : Input E b → Bool) (t : Raw d q) :
    (compile d port code).body.run (TruthCNF.Gate.value x) ((compile d port code).tableFlag t)=true ↔
      ∀ i, code (t.2 i)=(fun j => x (port t.1 i,j)) := by
  unfold compile
  rw [(TruthParallel.correct ..).2]
  change (tuples d port code).body.run (TruthCNF.Gate.value x)
    ((tuples d port code).out (Fintype.equivFin (Raw d q) t))=true ↔ _
  unfold tuples
  rw [(macros_value ..).2]
  dsimp only
  rw [Equiv.symm_apply_apply]
  rw [tuple_value]
  exact forall_congr' (fun i => prefixes_value b x (port t.1 i) (code (t.2 i)))

theorem flags_injective : Function.Injective (compile d port code).tableFlag := by
  unfold compile
  exact (TruthParallel.fresh_injective ..).comp (Fintype.equivFin (Raw d q)).injective

theorem compile_cost : (compile d port code).length=
    (prefixes E b).length+∑ v, q^(d v)*(2*d v+2) := by
  dsimp only [compile,tuples]
  rw [TruthParallel.length,macros_length]
  simp_rw [tuple_cost]
  have hs := Equiv.sum_comp (Fintype.equivFin (Raw d q)).symm
    (fun t : Raw d q => 2*d t.1+1)
  rw [hs,Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul]
  simp only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin]
  rw [Nat.add_assoc,← Finset.sum_add_distrib]
  congr 1

#print axioms prefixes_value
#print axioms prefixes_cost
#print axioms word_value
#print axioms tuple_value_actual
#print axioms flags_injective
#print axioms compile_cost

end Paper7.ColorFlags
