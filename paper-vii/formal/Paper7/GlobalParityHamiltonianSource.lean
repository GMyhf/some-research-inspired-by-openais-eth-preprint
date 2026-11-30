import Paper7.GlobalParityHamiltonianBijection
import Paper7.PermissionRightDeclaredNames

/-! The graph is defined on actual chronological literal occurrences.
Appending the two-polarity tautology for each declaration supplies
both lanes without changing a single model. -/
namespace Paper7.GlobalParityHamiltonianSource
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityHamiltonianGraph
def table (F:CNF (Fin n)):Table n F.length (total F) where
  owner i:=owner F ((numbering F).symm i)
  row i:=((numbering F).symm i).1
  sign i:=let e:Position F:=(numbering F).symm i;F[e.1][e.2].2
theorem owner_at (F:CNF (Fin n)) (e:Position F):(table F).owner ((numbering F) e)=owner F e:=by
  simp only [table,Equiv.symm_apply_apply]
theorem row_at (F:CNF (Fin n)) (e:Position F):(table F).row ((numbering F) e)=e.1:=by
  simp only [table,Equiv.symm_apply_apply]
theorem sign_at (F:CNF (Fin n)) (e:Position F):(table F).sign ((numbering F) e)=F[e.1][e.2].2:=by
  exact congrArg (fun p:Position F=>F[p.1][p.2].2) ((numbering F).symm_apply_apply e)

theorem literal (x:Fin n→Bool) (q:Literal (Fin n)):literalValue x q=true ↔ x q.1=q.2:=by
  rcases q with ⟨v,s⟩;cases s <;>cases eq:x v <;>simp [literalValue,eq]
theorem satisfied (F:CNF (Fin n)) (x:Fin n→Bool):(table F).Satisfies x ↔ Holds F x:=by
  constructor
  · intro yes C mem;obtain ⟨r,rfl⟩:=List.mem_iff_get.mp mem
    obtain ⟨p,loc,bit⟩:=yes r
    obtain ⟨e,rfl⟩:=(numbering F).surjective p
    rw [row_at] at loc;rw [sign_at,owner_at] at bit
    subst r;apply List.any_eq_true.mpr
    exact ⟨F[e.1][e.2],List.getElem_mem e.2.isLt,(literal x _).mpr bit⟩
  · intro ok r
    obtain ⟨q,in_,v⟩:=List.any_eq_true.mp (ok F[r] (List.getElem_mem r.isLt))
    obtain ⟨j,rfl⟩:=List.mem_iff_get.mp in_
    let e:Position F:=⟨r,j⟩
    exact ⟨numbering F e,row_at F e,(owner_at F e).symm ▸ (sign_at F e).symm ▸ (literal x _).mp v⟩
def padded (F:CNF (Fin n)):=F++PermissionRightDeclaredNames.tails n
theorem live (F:CNF (Fin n)):(table (padded F)).Both:=by
  let G:=padded F
  intro v b
  have mem:[(v,true),(v,false)]∈G:=List.mem_append_right _ (List.mem_ofFn.mpr ⟨v,rfl⟩)
  obtain ⟨r,at_⟩:=List.mem_iff_get.mp mem
  have occurs:(v,b)∈G[r]:=by change _∈G.get r;rw [at_];cases b <;>simp
  obtain ⟨j,which⟩:=List.mem_iff_get.mp occurs
  let e:Position G:=⟨r,j⟩
  refine ⟨numbering G e,?_,?_⟩
  · exact (owner_at G e).trans (congrArg Prod.fst which)
  · exact (sign_at G e).trans (congrArg Prod.snd which)
theorem keeps (F:CNF (Fin n)) (x:Fin n→Bool):Holds (padded F) x ↔ Holds F x:=by
  rw [padded,holds_append];exact and_iff_left (PermissionRightDeclaredNames.all_hold x)
noncomputable def parsimonious (F:CNF (Fin n)):{x//Holds F x}≃(table (padded F)).Tours:=
  (Equiv.subtypeEquiv (Equiv.refl _) (fun x=>((satisfied (padded F) x).trans (keeps F x)).symm)).trans ((table (padded F)).models_tours (live F))
theorem exact_count (F:CNF (Fin n)):Nat.card {x//Holds F x}=Nat.card (table (padded F)).Tours:=Nat.card_congr (parsimonious F)
#print axioms parsimonious
#print axioms exact_count
end Paper7.GlobalParityHamiltonianSource

