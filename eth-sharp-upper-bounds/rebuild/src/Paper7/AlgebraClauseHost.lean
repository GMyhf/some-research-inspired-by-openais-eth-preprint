import Paper7.AlgebraSourceLabels
import Paper7.AlgebraForcedHost

/-! Source class filling is realized on the same physical bipartite
graph whose contraction is preserved, with explicit distinct unary
clause witnesses in every ordered full-word class. -/

namespace Paper7.SourceHost

open SourceFilling SourceLabels NativeNetwork Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R W V U:Type} [CommRing R] [Fintype W] [DecidableEq W] [Fintype V] [Fintype U]

/-- The graph obtained by subdividing each original wire once. Its two
ends see their old tensor and one common binary equality column. -/
noncomputable def subdivide (owner:U×Bool→V) (T: (v:V)→({e:U×Bool // owner e=v}→Bool)→R) : Net R :=
  ofTables owner Prod.fst T (fun u x=>if x ⟨(u,false),rfl⟩=x ⟨(u,true),rfl⟩ then 1 else 0)

def oldLoad (owner:U×Bool→V) (l:V→W) (d:U→W) := load (l ∘ owner) (d ∘ Prod.fst)

omit [Fintype V] in
theorem evenCol (owner:U×Bool→V) (l:V→W) (d:U→W) (s:W) :
    Even (∑r,oldLoad owner l d r s) := by
  simp_rw [oldLoad,load_sum]
  rw [sum_comm,Fintype.sum_prod_type]
  have sm (u:U) (b:Bool) : (∑r:W,if (l ∘ owner) (u,b)=r ∧ (d ∘ Prod.fst) (u,b)=s then 1 else 0)=
      if d u=s then 1 else 0 := by by_cases z:d u=s <;> simp [z]
  simp_rw [sm]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,←mul_sum]
  exact ⟨∑u:U,if d u=s then 1 else 0,by omega⟩

variable (owner:U×Bool→V) (l:V→W) (d:U→W) (H:ℕ)
abbrev Added := New (oldLoad owner l d) H

noncomputable def combined (T:(v:V)→({e:U×Bool // owner e=v}→Bool)→R) : Net R :=
  disjoint (subdivide owner T) (forced R (Added owner l d H))

noncomputable def rowWord : V ⊕ (Added owner l d H × Bool)→W :=
  Sum.elim l (fun e=>newRow (oldLoad owner l d) (evenCol owner l d) H e.1 e.2)
def colWord : U ⊕ Added owner l d H→W := Sum.elim d (newCol (oldLoad owner l d) H)

variable (T:(v:V)→({e:U×Bool // owner e=v}→Bool)→R)
theorem same_count : contraction (combined owner l d H T)=contraction (subdivide owner T) := padded_value _ _

theorem all_classes (ev:Even H) (room:∀r s,adjust (oldLoad owner l d r s)≤H) (r s:W) :
    load ((rowWord owner l d H) ∘ (combined owner l d H T).left)
      ((colWord owner l d H) ∘ (combined owner l d H T).right) r s=H := by
  rw [load_sum]
  change (∑e:(U×Bool) ⊕ (Added owner l d H×Bool),if rowWord owner l d H ((combined owner l d H T).left e)=r ∧ colWord owner l d H ((combined owner l d H T).right e)=s then 1 else 0)=H
  rw [Fintype.sum_sum_type]
  change (∑e:U×Bool,if l (owner e)=r ∧ d e.1=s then 1 else 0)+
    (∑e:Added owner l d H×Bool,if newRow _ (evenCol owner l d) H e.1 e.2=r ∧ newCol _ H e.1=s then 1 else 0)=H
  simpa only [load_sum,oldLoad,Function.comp_apply] using
    filled (oldLoad owner l d) (evenCol owner l d) ev room r s

abbrev HostClass (r s:W) := {e:(combined owner l d H T).E //
  (rowWord owner l d H) ((combined owner l d H T).left e)=r ∧
  (colWord owner l d H) ((combined owner l d H T).right e)=s}

def clauseWire (r s:W) (i:Fin (halfFill H (oldLoad owner l d r s))) : HostClass owner l d H T r s :=
  ⟨.inr (.inr ⟨s,r,i⟩,true),rfl,rfl⟩

theorem clause_injective (r s:W) : Function.Injective (clauseWire owner l d H T r s) := by
  intro i j h
  have hh := congrArg Subtype.val h
  cases hh;rfl

theorem forced_row (r s:W) (i:Fin (halfFill H (oldLoad owner l d r s)))
    (x:(combined owner l d H T).E→Bool) :
    (combined owner l d H T).lval ((combined owner l d H T).left (clauseWire owner l d H T r s i).val) x=
    if x (clauseWire owner l d H T r s i).val then 1 else 0 := rfl

#print axioms same_count
#print axioms all_classes
#print axioms clause_injective
#print axioms forced_row

end Paper7.SourceHost
