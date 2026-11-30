import Paper7.AlgebraPermissionPositiveCircuit
import Paper7.CircuitInlining

/-! Lower an actual positive indexed register program to a monotone
shared arithmetic circuit without paying the degree-extraction factor. -/
namespace Paper7.PermissionMonotoneProgram
open SharedCircuit TreeDescent CircuitInlining PermissionSignedDAG PermissionPositiveCircuit MvPolynomial
noncomputable section
variable {J K:Type}[Field K][LinearOrder K][IsStrictOrderedRing K]
def emit {n:ℕ}:ArithGate J K n→Macro J K n
  | .input j=>.wiring (fun _=>.inl (.inl j))
  | .constant c=>.wiring (fun _=>.inr c)
  | .add i j=>.gate .add (.inl (.inr i)) (.inl (.inr j))
  | .mul i j=>.gate .mul (.inl (.inr i)) (.inl (.inr j))
  | .sub .. | .oneMinus ..=>.wiring (fun _=>.inr 0)
def macros :{n:ℕ}→Program (ArithGate J K) n→Program (Macro J K) n
  | _,.empty=>.empty
  | _,.push p g=>.push (macros p) (emit g)
def direct {n:ℕ}(p:Program (ArithGate J K) n)(o:Fin n):Circuit K J Unit:=select (macros p) o
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem budget_ {n:ℕ}(p:Program (ArithGate J K) n):budget (macros p)≤n:=by
  induction p with | empty=>rfl | push p g ih=>cases g <;> simp only [macros,budget,emit,Circuit.gates] <;> omega

omit [IsStrictOrderedRing K] in
theorem safe_emit {n:ℕ}(g:ArithGate J K n)(ok:allowed g):safe (emit g):=by
  cases g with
  | input j=>exact fun _=>True.intro
  | constant c=>exact fun _=>ok
  | add i j | mul i j=>exact ⟨True.intro,True.intro⟩
  | sub i j | oneMinus i=>exact ok.elim

omit [IsStrictOrderedRing K] in
theorem safe_inline {n:ℕ}(p:Program (ArithGate J K) n)(ok:positive p):safe (inline (macros p)):=by
  induction p with
  | empty=>rintro (j|o);exact True.intro;exact o.elim0
  | push p g ih=>
    refine ⟨ih ok.1,⟨fun _=>True.intro,safe_emit g ok.2⟩,?_⟩
    rintro (i|j);exact True.intro;exact Fin.cases True.intro (fun _=>True.intro) j

omit [IsStrictOrderedRing K] in
theorem run_ {n:ℕ}(p:Program (ArithGate J K) n)(ok:positive p):
    (macros p).run (interpretation C X)=p.formal.values X:=by
  induction p with
  | empty=>funext i;exact i.elim0
  | push p g ih=>
    funext i;refine Fin.cases ?_ (fun j=>congrFun (ih ok.1) j) i
    have eq:=ih ok.1
    change interpretation C X (emit g) ((macros p).run (interpretation C X))=ArithGate.interpret X (g.mapConstants C) (p.formal.values X)
    rw [eq]
    cases g with
    | input j | constant c | add i j | mul i j=>rfl
    | sub i j | oneMinus i=>exact ok.2.elim

omit [IsStrictOrderedRing K] in
theorem synthesis {n:ℕ}(p:Program (ArithGate J K) n)(o:Fin n)(ok:positive p):
    safe (direct p o) ∧ (direct p o).gates≤n ∧ (direct p o).evalMap C X ()=p.formal.values X o:=
  ⟨⟨safe_inline p ok,fun _=>True.intro⟩,(select_cost ..).le.trans (budget_ p),
    (select_values C _ _ _).trans (congrFun (run_ p ok) o)⟩

#print axioms synthesis
end
end Paper7.PermissionMonotoneProgram
