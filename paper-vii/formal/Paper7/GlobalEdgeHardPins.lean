import Paper7.GlobalEdgeLabels
import Paper7.TruthCNF
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Size

/-! A literal gate verifier for the two w-bit labels on every physical
edge, followed by the ordinary deterministic gate-CNF transformation.
Input leaves, Boolean operations and the final true constant are charged.
-/
namespace Paper7.GlobalEdge.HardPins
open BooleanExpressions SharedCircuit

abbrev Input (m w : ℕ) := Fin m × Bool × Fin w

def equalBit {I : Type} (a b : I) : Expr I :=
  .or (.and (.input a) (.input b)) (.and (.not (.input a)) (.not (.input b)))

theorem equalBit_value {I : Type} (a b : I) (x : I → Bool) :
    (equalBit a b).eval x=true ↔ x a=x b := by
  cases ha : x a <;> cases hb : x b <;> simp [equalBit,Expr.eval,ha,hb]

theorem equalBit_charge {I : Type} (a b : I) : (equalBit a b).charge=13 := rfl

def coordinates (m w : ℕ) : List (Fin m × Fin w) :=
  (List.finRange m).flatMap fun e => (List.finRange w).map fun k => (e,k)

theorem coordinate_mem (m w : ℕ) (e : Fin m) (k : Fin w) : (e,k)∈coordinates m w := by
  simp [coordinates]

theorem coordinates_length (m w : ℕ) : (coordinates m w).length=m*w := by
  simp [coordinates,List.length_flatMap]

def verifier (m w : ℕ) : Expr (Input m w) :=
  all ((coordinates m w).map fun ek => equalBit (ek.1,false,ek.2) (ek.1,true,ek.2))

theorem verifier_value (m w : ℕ) (x : Input m w → Bool) :
    (verifier m w).eval x=true ↔ ∀e k,x (e,false,k)=x (e,true,k) := by
  rw [verifier,all_eval]
  constructor
  · intro h e k
    exact (equalBit_value _ _ x).mp (h _ (List.mem_map.mpr ⟨(e,k),coordinate_mem m w e k,rfl⟩))
  · intro h z hz
    obtain ⟨⟨e,k⟩,_,rfl⟩ := List.mem_map.mp hz
    exact (equalBit_value _ _ x).mpr (h e k)

theorem verifier_charge (m w : ℕ) : (verifier m w).charge=15*(m*w)+1 := by
  rw [verifier,all_charge]
  simp only [List.map_map,Function.comp_def,equalBit_charge,List.map_const',List.sum_replicate,
    List.length_map,coordinates_length,nsmul_eq_mul,Nat.cast_id]
  omega

def digits {m w : ℕ} (x : Half (E:=Fin m) (2^w)) : Input m w → Bool :=
  fun ek => (x ek.1 ek.2.1).val.testBit ek.2.2.val

theorem label_eq_iff (w : ℕ) (x y : Fin (2^w)) :
    x=y ↔ ∀k : Fin w,x.val.testBit k.val=y.val.testBit k.val := by
  constructor
  · rintro rfl k; rfl
  · intro h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases low : k<w
    · exact h ⟨k,low⟩
    · have bound := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt low)
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le bound),Nat.testBit_lt_two_pow (y.isLt.trans_le bound)]

theorem consistent_verifier {m w : ℕ} (x : Half (E:=Fin m) (2^w)) :
    (verifier m w).eval (digits x)=true ↔ consistent (2^w) x := by
  rw [verifier_value]
  exact forall_congr' fun e => (label_eq_iff w (x e false) (x e true)).symm

def built (m w : ℕ) := build (verifier m w) Program.empty

def gateProgram (m w : ℕ) := TruthCNF.ofNand (built m w).body

def gateCNF (m w : ℕ) := TruthCNF.withOutput (gateProgram m w) (built m w).output

theorem gate_size (m w : ℕ) : (built m w).length=15*(m*w)+1 := by
  simpa [built] using (build_length (verifier m w) Program.empty).trans (by simp [verifier_charge])

theorem gate_value (m w : ℕ) (x : Input m w → Bool) :
    (gateProgram m w).run (TruthCNF.Gate.value x) (built m w).output=(verifier m w).eval x := by
  rw [gateProgram,TruthCNF.ofNand_correct]
  exact (build_correct (verifier m w) Program.empty x).2

theorem unique_auxiliary (m w : ℕ) (x : Input m w → Bool)
    (a : Fin (built m w).length → Bool) :
    DefinitionalCNF.Holds (TruthCNF.encode (gateProgram m w)) (Sum.elim x a) ↔
      a=(gateProgram m w).run (TruthCNF.Gate.value x) :=
  TruthCNF.unique_extension _ x a

theorem hard_pin_extension {m w : ℕ} (x : Half (E:=Fin m) (2^w))
    (a : Fin (built m w).length → Bool) :
    DefinitionalCNF.Holds (gateCNF m w) (Sum.elim (digits x) a) ↔
      a=(gateProgram m w).run (TruthCNF.Gate.value (digits x)) ∧ consistent (2^w) x := by
  rw [gateCNF,TruthCNF.output_characterization,gate_value,consistent_verifier]

theorem hard_pin_unique {m w : ℕ} (x : Half (E:=Fin m) (2^w)) :
    (∃!a,DefinitionalCNF.Holds (gateCNF m w) (Sum.elim (digits x) a)) ↔ consistent (2^w) x := by
  constructor
  · rintro ⟨a,ha,_⟩
    exact ((hard_pin_extension x a).mp ha).2
  · intro h
    refine ⟨_,(hard_pin_extension x _).mpr ⟨rfl,h⟩,?_⟩
    intro a ha
    exact ((hard_pin_extension x a).mp ha).1

theorem cnf_size (m w : ℕ) :
    (gateCNF m w).length≤4*(15*(m*w)+1)+1 ∧ ∀c∈gateCNF m w,c.length≤3 := by
  simpa only [gate_size] using TruthCNF.output_size (gateProgram m w) (built m w).output

theorem vertex_tuple_verifier {V : Type} {m w : ℕ} (p : Fin m → Bool → V)
    (a : Tuples p (2^w)) :
    (verifier m w).eval (digits (flatten p (2^w) a))=true ↔ compatible p (2^w) a :=
  consistent_verifier _

#print axioms gate_size
#print axioms hard_pin_unique
#print axioms cnf_size
#print axioms vertex_tuple_verifier
end Paper7.GlobalEdge.HardPins
