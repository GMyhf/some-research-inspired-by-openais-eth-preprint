import Paper7.HamiltonianFlowCounters

/-! Five incident physical values suffice for every local check. Each
input power is paid with D separate variable-or-one rows, so all table
entries are literal p-projection wires, including arbitrary field constants. -/
noncomputable section
namespace Paper7.HamiltonianLedger
open HamiltonianFlow HamiltonianResidual HamiltonianNetwork TreeDescent MvPolynomial SharedCircuit
open scoped BigOperators Classical
variable {I K:Type} [Field K] {n D:ℕ}

abbrev Facet (n D:ℕ):=Unit⊕(Fin D⊕Boundary n)
abbrev head_ : Site n := .inl (some 0)
abbrev budget_ : Site n := .inl none
abbrev split_ (i:Fin 2):Site n := .inr (.inl i)

def ports : Facet n D→Fin 5→Site n
  | .inl _=>![head_,split_ 0,split_ 1,budget_,budget_]
  | .inr (.inl _)=>![head_,split_ 0,split_ 1,budget_,budget_]
  | .inr (.inr i)=>![head_,split_ 0,split_ 1,.inl (oldName i),.inr (.inr i)]

def powerWire (b:Branch I K n) (j:ℕ):Wire K I:=
  if j<b.exponent then b.input.elim (.inr 1) .inl else .inr 1

def weights (g:ArithGate I K n) (base:Fin n→K) (f:Facet n D) (z:Fin 5→Alphabet D):Wire K I:=
  let b:=choice g base (z 0).val (z 1).val (z 2).val
  match f with
  | .inl _=>.inr (if (z 1).val≤(z 0).val ∧ (z 2).val≤(z 1).val ∧ b.shift≤(z 3).val then b.factor else 0)
  | .inr (.inl j)=>powerWire b j.val
  | .inr (.inr i)=>.inr (if z 4=Fin.ofNat (D+1) (update b i (z 3).val) then 1 else 0)

def layer (g:ArithGate I K n) (base:Fin n→K) (D:ℕ):Rows (Site n) (Alphabet D) I K 5:=
  ⟨Facet n D,inferInstance,ports,weights g base⟩

theorem power_value (b:Branch I K n) (j:ℕ):
    Wire.evalMap C X (powerWire b j)=if j<b.exponent then b.input.elim 1 X else 1:=by
  unfold powerWire;split
  · cases b.input <;>simp [Wire.evalMap,Option.elim]
  · simp [Wire.evalMap]

theorem contribution (g:ArithGate I K n) (base:Fin n→K) (x:State (n+1) D)
    (c:Fin 2→Alphabet D) (z:State n D):
    let b:=make g base x (c 0) (c 1)
    (layer g base D).value (Sum.elim x (Sum.elim c z))=
      if legal x (c 0) (c 1) b ∧ z=next b x then b.monomial else 0:=by
  let b:=make g base x (c 0) (c 1)
  let y:=Sum.elim x (Sum.elim c z)
  let row:=fun k:Facet n D=>Wire.evalMap C X (weights g base k (y∘ports k))
  change (∏k,row k)=if legal x (c 0) (c 1) b ∧ z=next b x then b.monomial else 0
  have main (u:Unit):row (.inl u)=if legal x (c 0) (c 1) b then C b.factor else 0:=by
    change C (if (c 0).val≤(x (some 0)).val ∧ (c 1).val≤(c 0).val ∧ b.shift≤(x none).val then b.factor else 0)=_
    by_cases yes:legal x (c 0) (c 1) b
    · rw [if_pos yes];unfold legal at yes;rw [if_pos yes]
    · rw [if_neg yes];unfold legal at yes;rw [if_neg yes,map_zero]
  have pow_ (i:Fin D):row (.inr (.inl i))=if i.val<b.exponent then b.input.elim 1 X else 1:=power_value b i.val
  have eq_ (i:Boundary n):row (.inr (.inr i))=if z i=next b x i then 1 else 0:=by
    change C (if z i=next b x i then (1:K) else 0)=_
    split <;>simp
  rw [Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_sum_type,main]
  simp_rw [pow_,eq_]
  have fit:b.exponent≤D:=(exponent_le g base _ _ _).trans (Nat.le_of_lt_succ (x (some 0)).isLt)
  rw [basic_power _ _ _ fit,Fintype.prod_boole]
  by_cases j:z=next b x
  · by_cases h:legal x (c 0) (c 1) b <;>simp [h,j,Branch.monomial]
  · have p:¬∀i,z i=next b x i:=fun h=>j (funext h)
    by_cases h:legal x (c 0) (c 1) b <;>simp [h,j,p]

end Paper7.HamiltonianLedger
#print axioms Paper7.HamiltonianLedger.contribution
