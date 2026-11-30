import Paper7.AlgebraPermissionUniversalOccurrenceCount
import Paper7.AlgebraPermissionBridgeGateLeaf

/-! The ordinary verifier syntax on raw variable, occurrence, threshold
witness and free-padding bits. Four explicit binary comparisons select
the correct signed-matrix threshold at each occurrence. -/
namespace Paper7.PermissionUniversalVerifier
open DefinitionalCNF CNFCloning FiniteThreshold BooleanExpressions PermissionBridgeGateLeaf
  PermissionUniversalClause PermissionUniversalOccurrenceCount
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V) (Q:Matrix Bool Bool ℤ) (p k:ℕ)
abbrev Bits:=V⊕((Position F)⊕(((Position F)×Fin p)⊕Fin k))
def var (v:V):Bits F p k:=.inl v
def occ (e:Position F):Bits F p k:=.inr (.inl e)
def block (e:Position F) (j:Fin p):Bits F p k:=.inr (.inr (.inl (e,j)))
def extra (j:Fin k):Bits F p k:=.inr (.inr (.inr j))
def choose {I:Type} (q:I) (s t:Expr I):Expr I:=.or (.and (.input q) s) (.and (.not (.input q)) t)
theorem choice {I:Type} (q:I) (s t:Expr I) (x:I→Bool):(choose q s t).eval x=if x q then s.eval x else t.eval x:=by
  cases h:x q <;> simp [choose,Expr.eval,h]

noncomputable def compare (e:Position F) (s t:Bool):Expr (Bits F p k):=
  lessConstant (block F p k e) (digits p (Q s t:FinitePrecision.Word p).val)
noncomputable def accepted (e:Position F):Expr (Bits F p k):=
  choose (var F p k (owner F e)) (choose (occ F p k e) (compare F Q p k e true true) (compare F Q p k e true false))
    (choose (occ F p k e) (compare F Q p k e false true) (compare F Q p k e false false))
def signedLit (c:Fin F.length) (j:Fin F[c].length):Expr (Bits F p k):=
  let z:=Expr.input (occ F p k ⟨c,j⟩)
  if F[c][j].2 then z else z.not
def clauseTest (c:Fin F.length):Expr (Bits F p k):=some_ (signedLit F p k c)
noncomputable def check:Expr (Bits F p k):=
  .and (every (clauseTest F p k)) (every (fun i:Fin (Fintype.card (Position F))=>accepted F Q p k ((Fintype.equivFin _).symm i)))

def Valid (x:Bits F p k→Bool):Prop:=
  Good F (x∘occ F p k) ∧ ∀e,number (x∘block F p k e)<threshold F Q p (x∘var F p k) (x∘occ F p k) e

theorem lit (c:Fin F.length) (j:Fin F[c].length) (x:Bits F p k→Bool):
    (signedLit F p k c j).eval x=(if F[c][j].2 then x (occ F p k ⟨c,j⟩) else !(x (occ F p k ⟨c,j⟩))):=by
  unfold signedLit;split <;> rfl

theorem clause_true (c:Fin F.length) (x:Bits F p k→Bool):
    (clauseTest F p k c).eval x=true ↔ ok F[c] (fun j=>x (occ F p k ⟨c,j⟩))=true:=by
  rw [clauseTest,some_true];simp only [ok,List.any_eq_true,List.mem_ofFn,id_eq,lit]
  constructor
  · rintro ⟨j,hj⟩;exact ⟨_,⟨j,rfl⟩,hj⟩
  · rintro ⟨u,⟨j,rfl⟩,hj⟩;exact ⟨j,hj⟩

theorem local_true (e:Position F) (x:Bits F p k→Bool):
    (accepted F Q p k e).eval x=true ↔ number (x∘block F p k e)<threshold F Q p (x∘var F p k) (x∘occ F p k) e:=by
  have each (s t:Bool):(compare F Q p k e s t).eval x=true ↔ number (x∘block F p k e)<(Q s t:FinitePrecision.Word p).val:=by
    rw [compare,lessConstant_correct,number_digits _ _ (ZMod.val_lt _)]
  simp only [accepted,choice,threshold,Function.comp_apply]
  cases x (var F p k (owner F e)) <;> cases x (occ F p k e) <;> simp only [if_false,if_true,Bool.false_eq_true,each]

theorem semantics (x:Bits F p k→Bool):(check F Q p k).eval x=true ↔ Valid F Q p k x:=by
  simp only [check,Expr.eval,Bool.and_eq_true,all_true,clause_true,local_true,Valid,Good]
  constructor
  · rintro ⟨hc,hd⟩;refine ⟨hc,fun e=>?_⟩;simpa using hd (Fintype.equivFin _ e)
  · rintro ⟨hc,hd⟩;exact ⟨hc,fun i=>hd _⟩

#print axioms semantics
end Paper7.PermissionUniversalVerifier
