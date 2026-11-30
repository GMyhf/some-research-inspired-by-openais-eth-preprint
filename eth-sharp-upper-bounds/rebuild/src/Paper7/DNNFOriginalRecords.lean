import Paper7.DNNFOriginalAddresses

/-! Translate the actual child pointers into strictly earlier table
indices. Each present source constraint is read only at its own leaf. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree.Binary
open Finset
open scoped Classical
variable {V J:Type} [DecidableEq V]

def labelRows : (t:Binary V)→Finset (t.bag→Bool)
  | .leaf b=>b.rows
  | .pass _ _ | .forget _ _ | .join _ _ _=>univ

def generate (t:Binary V) (take:(j:t.Occ)→t.code j<t.code t.top→J) : BagStep V J :=
  match t with
  | .leaf _=>.leaf
  | .pass _ q=>.pass (take (some q.top) (q.code_lt _))
  | .forget v q=>.forget v (take (some q.top) (q.code_lt _))
  | .join _ p q=>.join (take (some (.inl p.top)) (by change p.code p.top<p.size+q.size;have h:=p.code_lt p.top;omega))
      (take (some (.inr q.top)) (by change p.size+q.code q.top<p.size+q.size;have h:=q.code_lt q.top;omega))

omit [DecidableEq V] in
theorem owns_step (t:Binary V) (take:(j:t.Occ)→t.code j<t.code t.top→J) (sets:J→Finset V)
    [DecidableEq V] (eq:∀j h,sets (take j h)=(t.sub j).owned) : (generate t take).owned sets=t.owned := by
  cases t <;> simp [generate,BagStep.owned,owned,eq,sub,top_sub]

theorem accepts_step (t:Binary V) (z:V→Bool) (take:(j:t.Occ)→t.code j<t.code t.top→J)
    (p:J→Prop) (eq:∀j h,p (take j h)↔(t.sub j).holds z) :
    ((fun i:t.bag=>z i.val)∈labelRows t ∧ (generate t take).accept p) ↔ t.holds z := by
  cases t <;> simp [generate,BagStep.accept,holds,labelRows,eq,sub,top_sub,Bag.holds]
  rfl

def localOK (b:Finset V) (step:BagStep V J) (bags owned:J→Finset V) := match step with
  | .leaf=>True
  | .pass j=>bags j⊆b
  | .forget v j=>bags j⊆insert v b ∧ v∉owned j
  | .join j k=>bags j⊆b ∧ bags k⊆b ∧ Disjoint (owned j) (owned k)

theorem valid_step (t:Binary V) (take:(j:t.Occ)→t.code j<t.code t.top→J) (bs os:J→Finset V)
    (hb:∀j h,bs (take j h)=(t.sub j).bag) (ho:∀j h,os (take j h)=(t.sub j).owned) (h:t.valid) :
    localOK t.bag (generate t take) bs os := by
  cases t with
  | leaf=>trivial
  | pass b q=>simpa only [localOK,generate,bag,hb,sub,top_sub] using h.2
  | forget v q=>simp only [localOK,generate,bag,hb,ho,sub,top_sub,insert_erase h.2.1,Subset.rfl,true_and];exact h.2.2
  | join b p q=>simpa only [localOK,generate,bag,hb,ho,sub,top_sub] using h.2.2

def item (t:Binary V) (i:Fin t.size) := t.sub (t.index.symm i)

def child (t:Binary V) (i:Fin t.size) (j:(t.item i).Occ) (sm:(t.item i).code j<(t.item i).code (t.item i).top) : Fin i.val :=
  ⟨t.code (t.put (t.index.symm i) j),by
    let x:=t.index.symm i
    obtain ⟨k,offset⟩:=interval t x
    have lower:=offset j;have root:=offset (t.sub x).top
    rw [put_top] at root
    have exactIndex:t.code x=i.val:=congrArg Fin.val (t.index.apply_symm_apply i)
    change (t.sub x).code j<(t.sub x).code (t.sub x).top at sm
    change t.code (t.put x j) < i.val
    omega⟩

omit [DecidableEq V] in
theorem child_item (t:Binary V) (i:Fin t.size) (j:(t.item i).Occ) (sm) :
    t.item (down i (t.child i j sm))=(t.item i).sub j := by
  have eq:t.index.symm (down i (t.child i j sm))=t.put (t.index.symm i) j := by
    apply t.index.injective
    rw [Equiv.apply_symm_apply];rfl
  rw [item,eq,put_sub];rfl

def registered (t:Binary V) : Nice V t.size where
  bag i := (t.item i).bag
  rows i := labelRows (t.item i)
  enumerate i := (t.item i).bag.equivFin.symm
  step i := generate (t.item i) (t.child i)
  root := t.index t.top

theorem registered_top (t:Binary V) : t.item t.registered.root=t := by simp [registered,item,top_sub]

end Paper7.DNNF.OrdinaryTree.Binary
#print axioms Paper7.DNNF.OrdinaryTree.Binary.child_item
