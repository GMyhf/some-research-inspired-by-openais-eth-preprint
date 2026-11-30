import Paper7.DNNFOriginalTree

/-! Construct actual introduce/forget chains on a source tree edge.
Forgetting uses each member of the named bag difference exactly once. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree
open Finset
open scoped Classical
variable {V:Type} [DecidableEq V]

inductive Binary (V:Type) where
  | leaf (label:Bag V)
  | pass (target:Finset V) (child:Binary V)
  | forget (v:V) (child:Binary V)
  | join (target:Finset V) (left right:Binary V)

namespace Binary
def bag : Binary V→Finset V
  | .leaf b=>b.vars
  | .pass s _=>s
  | .forget v q=>q.bag.erase v
  | .join s _ _=>s
def owned : Binary V→Finset V
  | .leaf _=>∅
  | .pass _ t=>t.owned
  | .forget v t=>insert v t.owned
  | .join _ p q=>p.owned∪q.owned
def size : Binary V→ℕ
  | .leaf _=>1
  | .pass _ q=>q.size+1
  | .forget _ q=>q.size+1
  | .join _ p q=>p.size+q.size+1
def holds : Binary V→(V→Bool)→Prop
  | .leaf b,z=>b.holds z
  | .pass _ q,z=>q.holds z
  | .forget _ q,z=>q.holds z
  | .join _ p q,z=>p.holds z ∧ q.holds z
def valid : Binary V→Prop
  | .leaf _=>True
  | .pass b q=>q.valid ∧ q.bag⊆b
  | .forget v q=>q.valid ∧ v∈q.bag ∧ v∉q.owned
  | .join b p q=>p.valid ∧ q.valid ∧ p.bag⊆b ∧ q.bag⊆b ∧ Disjoint p.owned q.owned
def bounded (w:ℕ) (t:Binary V) : Prop := t.bag.card≤w ∧ match t with
  | .leaf _=>True
  | .pass _ q=>q.bounded w
  | .forget _ q=>q.bounded w
  | .join _ p q=>p.bounded w ∧ q.bounded w

def drops : List V→Binary V→Binary V
  | [],t=>t
  | i::is,t=>drops is (.forget i t)

theorem drops_shape (xs:List V) (t:Binary V) :
    (drops xs t).bag=t.bag\xs.toFinset ∧ (drops xs t).owned=t.owned∪xs.toFinset ∧
    (drops xs t).size=t.size+xs.length ∧ ∀z,(drops xs t).holds z↔t.holds z := by
  induction xs generalizing t with
  | nil=>simp [drops]
  | cons a xs ih=>
    obtain ⟨b,o,l,truth⟩:=ih (.forget a t)
    refine ⟨?_,?_,?_,truth⟩
    · rw [drops,b,bag,List.toFinset_cons];ext i;simp only [mem_sdiff,mem_erase,mem_insert];tauto
    · rw [drops,o,owned,List.toFinset_cons];ext i;simp only [mem_union,mem_insert];tauto
    · simp only [drops,l,size,List.length_cons];omega

theorem drops_valid (xs:List V) (t:Binary V) (ok:t.valid) (nodup:xs.Nodup)
    (inside:xs.toFinset⊆t.bag) (outside:Disjoint t.owned xs.toFinset) : (drops xs t).valid := by
  induction xs generalizing t with
  | nil=>exact ok
  | cons a xs ih=>
    obtain ⟨notin,tail⟩:=List.nodup_cons.mp nodup
    have aMem:a∈(a::xs).toFinset:=by simp
    have yes:a∈t.bag:=inside aMem
    have no:a∉t.owned:=fun h=>disjoint_left.mp outside h aMem
    apply ih (.forget a t) ⟨ok,yes,no⟩ tail
    · intro i hi
      exact mem_erase.mpr ⟨fun e=>notin (e ▸ List.mem_toFinset.mp hi),inside (by simp [List.mem_toFinset.mp hi])⟩
    · apply disjoint_left.mpr;intro i hi hx
      rcases mem_insert.mp hi with rfl|own
      · exact notin (List.mem_toFinset.mp hx)
      · exact disjoint_left.mp outside own (by simp [List.mem_toFinset.mp hx])

theorem bounded_root (t:Binary V) (w:ℕ) (h:t.bounded w) : t.bag.card≤w := by cases t <;> exact h.1

theorem drops_bounded (xs:List V) (t:Binary V) (w:ℕ) (h:t.bounded w) : (drops xs t).bounded w := by
  induction xs generalizing t with
  | nil=>exact h
  | cons a xs ih=>
    apply ih (.forget a t)
    exact ⟨(card_erase_le ..).trans (bounded_root t w h),h⟩

def bridge (target:Finset V) (t:Binary V) := pass target (drops (t.bag\target).toList t)

theorem bridge_shape (target:Finset V) (t:Binary V) :
    (bridge target t).bag=target ∧ (bridge target t).owned=t.owned∪(t.bag\target) ∧
    (bridge target t).size=t.size+(t.bag\target).card+1 ∧ ∀z,(bridge target t).holds z↔t.holds z := by
  obtain ⟨_,o,l,truth⟩:=drops_shape (t.bag\target).toList t
  exact ⟨rfl,by simpa [bridge,owned] using o,by simp [bridge,size,l],truth⟩

theorem bridge_valid (target:Finset V) (t:Binary V) (h:t.valid) (sep:Disjoint t.owned t.bag) :
    (bridge target t).valid := by
  refine ⟨drops_valid _ _ h (nodup_toList _) (by simp) (by simpa using disjoint_of_subset_right (sdiff_subset (t:=target)) sep),?_⟩
  rw [(drops_shape _ _).1,toList_toFinset]
  intro i hi;obtain ⟨inbag,nout⟩:=mem_sdiff.mp hi
  by_contra no;exact nout (mem_sdiff.mpr ⟨inbag,no⟩)

theorem bridge_bounded (target:Finset V) (t:Binary V) (w:ℕ) (b:target.card≤w) (h:t.bounded w) :
    (bridge target t).bounded w := ⟨b,drops_bounded _ _ w h⟩

end Binary
end Paper7.DNNF.OrdinaryTree
#print axioms Paper7.DNNF.OrdinaryTree.Binary.bridge_valid
