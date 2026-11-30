import Paper7.NativeBooleanQueryFields
import Paper7.CircuitLanguageResidueHeaders

/-! The standard pair header and original arithmetic input header are
read from their actual source bits. Every extra witness bit is required
to be zero, so the fixed witness budget introduces no new multiplicity. -/
namespace Paper7.NativeBoolean.BinaryQuery
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree UniformTableau
open CircuitLanguages.Preparation ResidueVerdict

def headerCell (L i : Term d):=((publicBase L).plus ((Term.constant 7).times i)).plus (.constant 1)

def guard (L n : Term d):Formula d:=Formula.allOf [
  ResidueHeaders.header (.constant 0) (publicSize L),
  every n (Formula.same false (.bit (headerCell L.up (ResidueSlices.index d)))),
  .bit (headerCell L n),
  every ((choiceSize L).minus n)
    (Formula.same false (.bit (((choiceBase L).up.plus n.up).plus (ResidueSlices.index d))))]

def Guards (raw : ℤ→Bool) (L n : ℕ):Prop:=
  ResidueHeaders.Header raw 0 (7*L) ∧
  (∀i : Fin n,raw (7*L+1+7*i.val+1:ℕ)=false) ∧
  raw (7*L+1+7*n+1:ℕ)=true ∧
  ∀i : Fin (7*L+1-n),raw (14*L+1+n+i.val:ℕ)=false

instance (raw : ℤ→Bool) (L n : ℕ) : Decidable (Guards raw L n):=by
  unfold Guards
  infer_instance

def flag (raw : ℤ→Bool) (L n : ℕ):Bool:=decide (Guards raw L n)

theorem header_cell (L i : Term d) (v : Fin d→ℕ) :
    (headerCell L i).eval v=7*L.eval v+1+7*i.eval v+1:=by
  simp only [headerCell,Term.plus,Term.eval,Bin.eval,Term.times_value,(sizes L v).2.1]

theorem guarded (L n : Term d) (v : Fin d→ℕ) (raw : ℤ→Bool) :
    (guard L n).value v raw=flag raw (L.eval v) (n.eval v):=by
  apply Bool.eq_iff_iff.mpr
  simp only [guard,Formula.all_value,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    ResidueHeaders.header_iff,every_iff,Formula.same_value,bit_value,header_cell,Term.lifted,
    Term.minus,Term.plus,Term.eval,Bin.eval,ResidueSlices.index,extend,Fin.lastCases_last,
    flag,decide_eq_true_eq,Guards,(sizes L v).1,(sizes L v).2.2.1,(sizes L v).2.2.2.1]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,fun i=>b i.val i.isLt,c,fun i=>d i.val i.isLt⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,fun i hi=>b ⟨i,hi⟩,c,fun i hi=>d ⟨i,hi⟩⟩

theorem guard_safe (L n : Term d) (v : Fin d→ℕ) (N : ℕ)
    (length_ : (totalSize L).eval v≤N) (small : n.eval v<L.eval v) : (guard L n).safe v N:=by
  obtain ⟨ps,pb,cb,cs,ts⟩:=sizes L v
  rw [ts] at length_
  apply (Formula.all_safe ..).mpr
  intro f mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · apply ResidueHeaders.header_safe
    change 0+(publicSize L).eval v<N
    rw [ps]
    omega
  · apply every_safe
    intro i hi
    apply same_safe
    change (headerCell L.up (ResidueSlices.index d)).eval (extend v i)<N
    rw [header_cell,Term.lifted]
    simp only [ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    omega
  · change (headerCell L n).eval v<N
    rw [header_cell]
    omega
  · apply every_safe
    intro i hi
    apply same_safe
    change (((choiceBase L).up.plus n.up).plus (ResidueSlices.index d)).eval (extend v i)<N
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last,cb]
    change i<(choiceSize L).eval v-n.eval v at hi
    rw [cs] at hi
    omega

#print axioms guarded
#print axioms guard_safe
end Paper7.NativeBoolean.BinaryQuery
