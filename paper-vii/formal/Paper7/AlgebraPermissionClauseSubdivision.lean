import Paper7.AlgebraPermissionClausePath
import Paper7.AlgebraPermissionUniversalRowForm

/-! An actual signed CNF subdividing each old occurrence by its own
sequence of fresh variables. The empty word keeps the old owner. -/
namespace Paper7.PermissionClauseSubdivision
open Finset DefinitionalCNF CNFCloning PermissionUniversalIndexedCNF PermissionUniversalClause
open scoped Classical BigOperators
variable {V:Type} (F:CNF V)
abbrev Var (n:ℕ):=V⊕(Position F×Fin n)
abbrev Index (n:ℕ):=Fin F.length⊕(Position F×Fin n)

def vertex {n:ℕ} (e:Position F):Fin (n+1)→Var F n:=
  Fin.cons (.inl (owner F e)) (fun t=>.inr (e,t))

def renamed {W:Type} (D:Clause V) (f:Fin D.length→W):Clause W:=
  List.ofFn (fun j:Fin D.length=>(f j,D[j].2))

def clauseList {n:ℕ} (l:Fin n→Fin 3):Index F n→Clause (Var F n)
  | .inl c=>renamed F[c] (fun j=>vertex F ⟨c,j⟩ (Fin.last n))
  | .inr (e,j)=>PermissionClauseTransfer.row (l j) (vertex F e j.castSucc) (.inr (e,j))

noncomputable def actual {n:ℕ} (l:Fin n→Fin 3):CNF (Var F n):=file (clauseList F l)

theorem size [Fintype V] {n:ℕ} (l:Fin n→Fin 3):
    (actual F l).length=F.length+Fintype.card (Position F)*n ∧
    Fintype.card (Var F n)=Fintype.card V+Fintype.card (Position F)*n:=by
  simp [actual,file,Index,Var,Fintype.card_prod]

theorem width {n:ℕ} (l:Fin n→Fin 3) (h:∀C∈F,C.length≤3):∀C∈actual F l,C.length≤3:=by
  intro C hc
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hc
  generalize hh:(Fintype.equivFin (Index F n)).symm i=c
  rcases c with c|⟨e,j⟩
  · simpa [clauseList,renamed] using h F[c] (List.getElem_mem ..)
  · simp [clauseList,PermissionClauseTransfer.row]

noncomputable def boundary (D:Clause V) (x:Fin D.length→Bool) (Q:Matrix Bool Bool ℤ):ℤ:=
  ∑y:Fin D.length→Bool,(if ok D y then (1:ℤ) else 0)*∏j:Fin D.length,Q (x j) (y j)

theorem renamed_value {W:Type} (D:Clause V) (f:Fin D.length→W) (x:W→Bool) (Q:Matrix Bool Bool ℤ):
    clause (renamed D f) x Q=boundary D (fun j=>x (f j)) Q:=by
  let eq:Fin D.length≃Fin (renamed D f).length:=finCongr (by simp [renamed])
  let words:=eq.arrowCongr (Equiv.refl Bool)
  have get (j:Fin D.length):(renamed D f)[eq j]=(f j,D[j].2):=by simp [renamed,eq]
  have bit (y:Fin D.length→Bool) (j:Fin D.length):words y (eq j)=y j:=by simp [words]
  unfold clause boundary
  rw [←words.sum_comp]
  apply sum_congr rfl;intro y _
  congr 1
  · apply if_congr _ rfl rfl
    rw [PermissionUniversalRowForm.ok_iff,PermissionUniversalRowForm.ok_iff]
    constructor
    · rintro ⟨j,h⟩;obtain ⟨t,rfl⟩:=eq.surjective j;rw [get,bit] at h;exact ⟨t,h⟩
    · rintro ⟨j,h⟩;exact ⟨eq j,by rw [get,bit];exact h⟩
  · rw [←eq.prod_comp];apply prod_congr rfl;intro j _;rw [get,bit]

#print axioms size
#print axioms width
#print axioms renamed_value
end Paper7.PermissionClauseSubdivision
