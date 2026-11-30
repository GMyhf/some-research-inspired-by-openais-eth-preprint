import Paper7.GlobalParityHamiltonianSource
import Paper7.PermanentEncoding

/-! Number connectors first and the occurrence triples in chronological
order, independently of any model. Counting unweighted arc sets, or
rooting the traversal at the first connector, has no rotation factor. -/
namespace Paper7.GlobalParityHamiltonianHard
open GlobalParityHamiltonianGraph GlobalParityHamiltonianSource Equiv PermanentEncoding HamiltonianWitness
open DefinitionalCNF
def N (n m h:ℕ):=n+m+3+h*3
def ids (n m h:ℕ):Vertex n m h≃Fin (N n m h):=
  ((Equiv.refl (Fin (n+m+3))).sumCongr finProdFinEquiv).trans finSumFinEquiv
def host (T:Table n m h) (i j:Fin (N n m h)):Bool:=T.graph ((ids n m h).symm i) ((ids n m h).symm j)
abbrev Supported {d:ℕ} (G:Fin d→Fin d→Bool):={f:Perm (Fin d)//f.IsCycleOn Set.univ ∧ ∀v,G v (f v)=true}
noncomputable def named (T:Table n m h):T.Tours≃Supported (host T):=by
  let e:=ids n m h
  apply Equiv.subtypeEquiv e.permCongr
  intro f;constructor
  · rintro ⟨cyc,edges⟩
    refine ⟨GlobalParitySortedCycle.relabel e f cyc,?_⟩;intro i
    change decide (T.arc (e.symm i) (e.symm ((e.permCongr f) i)))=true
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply];exact decide_eq_true (edges _)
  · rintro ⟨cyc,edges⟩
    have back:=GlobalParitySortedCycle.relabel e.symm (e.permCongr f) cyc
    rw [←Equiv.permCongr_symm,Equiv.symm_apply_apply] at back
    refine ⟨back,?_⟩;intro v;have z:=edges (e v)
    change decide (T.arc (e.symm (e v)) (e.symm ((e.permCongr f) (e v))))=true at z
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at z
    exact of_decide_eq_true z
noncomputable def selections (G:Fin d→Fin d→Bool):CycleSet (src G) (dst G)≃Supported G where
  toFun z:=⟨MatchingPermutation.perm (src G) (dst G) z.val.val z.val.property,z.property,
    (allowed_iff G _).mp (MatchingPermutation.perm_allowed (src G) (dst G) z.val.val z.val.property)⟩
  invFun f:=let ok:=(allowed_iff G _).mpr f.property.2
    let cov:=MatchingPermutation.selection_cover (src G) (dst G) (simple G) f.val ok
    ⟨⟨MatchingPermutation.selection (src G) (dst G) f.val,cov⟩,
      by change (MatchingPermutation.perm (src G) (dst G) _ cov).IsCycleOn Set.univ;rw [MatchingPermutation.perm_selection (src G) (dst G) (simple G) f.val ok];exact f.property.1⟩
  left_inv z:=Subtype.ext (Subtype.ext (MatchingPermutation.selection_perm (src G) (dst G) (simple G) z.val.val z.val.property))
  right_inv f:=Subtype.ext (MatchingPermutation.perm_selection (src G) (dst G) (simple G) f.val ((allowed_iff G _).mpr f.property.2))
noncomputable def original (F:CNF (Fin n)):=((parsimonious F).trans (named (table (padded F)))).trans (selections _).symm
theorem parsimonious_count (F:CNF (Fin n)):let G:=host (table (padded F))
    Nat.card {x//Holds F x}=Nat.card (CycleSet (src G) (dst G)):=Nat.card_congr (original F)
theorem root_ {n m h:ℕ}:ids n m h (mark (0:Fin (n+m+3)))=⟨0,by unfold N;omega⟩:=by apply Fin.ext;rfl
#print axioms original
#print axioms parsimonious_count
end Paper7.GlobalParityHamiltonianHard

