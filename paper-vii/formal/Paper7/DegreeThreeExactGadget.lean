import Paper7.DegreeThreeExactTable
import Paper7.DefinitionalCNF

/-! A parsimonious positive exact-one gadget for the disjunction of
three signed (or false-padding) literal occurrences. Its five auxiliary
bits are forced even when literals coincide or a clause is empty. -/
namespace Paper7.DegreeThreeHamiltonian.ExactGate
open DefinitionalCNF

def one (a b c:Bool):Prop:=a.toNat+b.toNat+c.toNat=1
instance (a b c:Bool):Decidable (one a b c):=by unfold one;infer_instance
def values (u v w:Bool):Fin 5→Bool:=
  let q:=!(u||v)
  let a:=!u && !q
  let b:=!v && !q
  ![q,a,b,!(a||b),!(q||(!w))]

theorem constant_ (t f:Bool):one t f f ↔ t=true ∧ f=false:=by cases t <;>cases f <;>decide
theorem negation (u b:Bool):one u b false↔b=(!u):=by cases u <;>cases b <;>decide

def legal (u v w:Bool) (z:Fin 5→Bool):Prop:=
  one u (z 0) (z 1) ∧ one v (z 0) (z 2) ∧ one (z 1) (z 2) (z 3) ∧ one (z 0) (!w) (z 4)

private theorem bits:∀u v w q a b c s:Bool,
    (one u q a ∧ one v q b ∧ one a b c ∧ one q (!w) s) ↔
    (u||v||w)=true ∧ q=values u v w 0 ∧ a=values u v w 1 ∧ b=values u v w 2 ∧ c=values u v w 3 ∧ s=values u v w 4:=by
  decide

theorem unique (u v w:Bool) (z:Fin 5→Bool):legal u v w z↔(u||v||w)=true ∧ z=values u v w:=by
  unfold legal;rw [bits];apply and_congr_right;intro _
  constructor
  · rintro ⟨q,a,b,c,s⟩;funext j;fin_cases j <;>assumption
  · rintro eq;exact ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2,congrFun eq 3,congrFun eq 4⟩

abbrev Signed (n m:ℕ):=Fin m→Fin 3→Option (Fin n×Bool)
def bit {n:ℕ} (x:Fin n→Bool):Option (Fin n×Bool)→Bool
  | none=>false
  | some p=>if p.2 then x p.1 else !(x p.1)
def Good {n m:ℕ} (A:Signed n m) (x:Fin n→Bool):Prop:=∀c,(bit x (A c 0)||bit x (A c 1)||bit x (A c 2))=true

def source {n:ℕ} (F:CNF (Fin n)):Signed n F.length:=fun c j=>F[c.val][j.val]?
theorem bounded_clause {n:ℕ} (C:Clause (Fin n)) (short:C.length≤3) (x:Fin n→Bool):clauseValue x C=
    (bit x (C[0]?)||bit x (C[1]?)||bit x (C[2]?)):=by
  obtain _|⟨a,C⟩:=C
  · rfl
  obtain _|⟨b,C⟩:=C
  · simp [clauseValue,literalValue,bit]
  obtain _|⟨c,C⟩:=C
  · simp [clauseValue,literalValue,bit]
  obtain _|⟨d,C⟩:=C
  · simp [clauseValue,literalValue,bit,Bool.or_assoc]
  · simp at short

theorem holds {n:ℕ} (F:CNF (Fin n)) (short:∀c∈F,c.length≤3) (x:Fin n→Bool):
    Good (source F) x↔Holds F x:=by
  constructor
  · intro h C mem;obtain ⟨i,rfl⟩:=List.mem_iff_get.mp mem
    rw [bounded_clause _ (short _ (List.get_mem ..))];exact h i
  · intro h c
    have at_:=h F[c.val] (List.getElem_mem c.isLt)
    rw [bounded_clause _ (short _ (List.getElem_mem c.isLt))] at at_;exact at_

end Paper7.DegreeThreeHamiltonian.ExactGate
#print axioms Paper7.DegreeThreeHamiltonian.ExactGate.unique
#print axioms Paper7.DegreeThreeHamiltonian.ExactGate.holds
