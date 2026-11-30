import Paper7.HamiltonianFlowFactors

/-! A fixed-arity finite graph for the exact dynamic sum of a shared
arithmetic program. Counter assignments glue successive layers once;
its size is quadratic in the program length and degree bound. -/
noncomputable section
namespace Paper7.HamiltonianLedger
open HamiltonianFlow HamiltonianResidual HamiltonianNetwork TreeDescent MvPolynomial SharedCircuit
open scoped BigOperators Classical
variable {I K:Type} [Field K] {n D:ℕ}

def network (D:ℕ):{n:ℕ}→Program (ArithGate I K) n→Open (Boundary n) (Alphabet D) I K 5
  | _,.empty=>⟨Empty,inferInstance,Rows.empty⟩
  | _,.push p g=>(network D p).join (layer g (fun j=>(p.run gate j).base) D)

theorem size (p:Program (ArithGate I K) n) (D:ℕ):
    Fintype.card (network D p).H≤(n+3)^2 ∧ Fintype.card (network D p).rows.F≤(n+2)*(n+D+3):=by
  induction p with
  | empty=>simp [network,Rows.empty]
  | @push n p g ih=>
    simp only [network,Open.join,Rows.union,Rows.reindex,layer,Facet,Boundary,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_option,Fintype.card_unit]
    obtain ⟨h,f⟩:=ih;constructor <;>nlinarith

theorem triangle {R:Type*} [AddCommMonoid R] (e:Alphabet D) (f:ℕ→ℕ→R):
    (∑c:Fin 2→Alphabet D,if (c 0).val≤e.val ∧ (c 1).val≤(c 0).val then f (c 0).val (c 1).val else 0)=
    ∑s∈Finset.range (e.val+1),∑l∈Finset.range (s+1),f s l:=by
  rw [←(finTwoArrowEquiv (Alphabet D)).symm.sum_comp,Fintype.sum_prod_type]
  trans ∑s:Alphabet D,if s.val≤e.val then ∑l∈Finset.range (s.val+1),f s.val l else 0
  · apply Finset.sum_congr rfl;intro s _
    change (∑l:Alphabet D,if s.val≤e.val ∧ l.val≤s.val then f s.val l.val else 0)=_
    by_cases small:s.val≤e.val
    · simp only [small,true_and,if_true];exact bounded_sum _ _ (Nat.le_of_lt_succ s.isLt) _
    · simp [small]
  · exact bounded_sum e.val D (Nat.le_of_lt_succ e.isLt) (fun s=>∑l∈Finset.range (s+1),f s l)

def amount (p:Program (ArithGate I K) n) (g:ArithGate I K n) (x:State (n+1) D) (s l:ℕ):P I K:=
  let b:=choice g (fun j=>(p.run gate j).base) (x (some 0)).val s l
  if b.shift≤(x none).val then b.monomial*budget p ((x none).val-b.shift) (b.advance (fun j=>(x (some j.succ)).val)) else 0

theorem each (p:Program (ArithGate I K) n) (g:ArithGate I K n) (x:State (n+1) D) (en:energy x≤D)
    (old:∀z:State n D,energy z≤D→(network D p).value z=objective p z) (c:Fin 2→Alphabet D):
    (∑z:State n D,(layer g (fun j=>(p.run gate j).base) D).value (Sum.elim x (Sum.elim c z))*(network D p).value z)=
    if (c 0).val≤(x (some 0)).val ∧ (c 1).val≤(c 0).val then amount p g x (c 0).val (c 1).val else 0:=by
  let b:=make g (fun j=>(p.run gate j).base) x (c 0) (c 1)
  simp_rw [contribution]
  change (∑z:State n D,(if legal x (c 0) (c 1) b ∧ z=next b x then b.monomial else 0)*(network D p).value z)=_
  by_cases u:(c 0).val≤(x (some 0)).val ∧ (c 1).val≤(c 0).val
  · rw [if_pos u]
    by_cases t:b.shift≤(x none).val
    · have ok:legal x (c 0) (c 1) b:=⟨u.1,u.2,t⟩
      obtain ⟨bounds,low⟩:=fits p g x (c 0) (c 1) en b rfl ok
      simp only [ok,true_and,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [old _ low]
      change b.monomial*objective p (next b x)=if b.shift≤(x none).val then b.monomial*budget p ((x none).val-b.shift) (b.advance (fun j=>(x (some j.succ)).val)) else 0
      rw [if_pos t];congr 1
      unfold objective;rw [bounds none];congr 1;funext j;exact bounds (some j)
    · have no:¬legal x (c 0) (c 1) b:=fun h=>t h.2.2
      simp [no,amount,show ¬(choice g (fun j=>(p.run gate j).base) (x (some 0)).val (c 0).val (c 1).val).shift≤(x none).val from t]
  · have no:¬legal x (c 0) (c 1) b:=fun h=>u ⟨h.1,h.2.1⟩
    rw [if_neg u];simp [no]

theorem correct (p:Program (ArithGate I K) n) (x:State n D) (en:energy x≤D):
    (network D p).value x=objective p x:=by
  induction p with
  | empty=>simp [network,Open.value,Rows.value,Rows.empty,objective,budget,powers,cut,Polynomial.coeff_one]
  | push p g ih=>
    rw [network,Open.joined]
    trans ∑c:Fin 2→Alphabet D,if (c 0).val≤(x (some 0)).val ∧ (c 1).val≤(c 0).val then amount p g x (c 0).val (c 1).val else 0
    · apply allSum;intro c;exact (allSum (fun _=>rfl)).trans (each p g x en ih c)
    · rw [triangle];exact (step p g (x none).val (fun j=>(x (some j)).val)).symm

end Paper7.HamiltonianLedger
#print axioms Paper7.HamiltonianLedger.size
#print axioms Paper7.HamiltonianLedger.correct
