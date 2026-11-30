import Paper7.AlgebraPermissionDiagonalOrder
import Paper7.CNFCloningOccurrences

/-! The chronological clone of an arbitrary declared three-width input.
Each real occurrence appends one distinct leaf to its own variable's
chain. The dedicated anchor makes the closure valid for unused
declarations as well. -/
namespace Paper7.PermissionOrderedClonePaths
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open scoped Classical BigOperators
abbrev Site (n h:ℕ):=Fin n⊕(Fin n⊕Fin h)
def root_ (v:Fin n):Site n h:=.inl v
def anchor (v:Fin n):Site n h:=.inr (.inl v)
def leaf (p:Fin h):Site n h:=.inr (.inr p)
def origin (o:Fin h→Fin n):Site n h→Fin n:=Sum.elim id (Sum.elim id o)
def tip (o:Fin h→Fin n) (v:Fin n):ℕ→Site n h
  | 0=>anchor v
  | i+1=>if hi:i<h then if o ⟨i,hi⟩=v then leaf ⟨i,hi⟩ else tip o v i else tip o v i
theorem tip_owner (o:Fin h→Fin n) (v:Fin n) (i:ℕ):origin o (tip o v i)=v:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [tip];split
               · split <;> assumption
               · exact ih
theorem latest (o:Fin h→Fin n) (i:Fin h):tip o (o i) (i.val+1)=leaf i:=by simp [tip,i.isLt]
def link (a b:V):Clause V:=[(a,false),(b,true)]
theorem link_holds (x:V→Bool) (a b:V):clauseValue x (link a b)=true ↔ (x a).toNat≤(x b).toNat:=by
  cases ha:x a <;> cases hb:x b <;> simp [link,clauseValue,literalValue,ha,hb]
def starts (_o:Fin h→Fin n):CNF (Site n h):=List.ofFn (fun v:Fin n=>link (root_ v) (anchor v))
def moves (o:Fin h→Fin n):CNF (Site n h):=List.ofFn (fun i:Fin h=>link (tip o (o i) i.val) (leaf i))
def closes (o:Fin h→Fin n):CNF (Site n h):=List.ofFn (fun v:Fin n=>link (tip o v h) (root_ v))
def cycles (o:Fin h→Fin n):=starts o++moves o++closes o
theorem ordered (o:Fin h→Fin n) (x:Site n h→Bool) (ok:Holds (cycles o) x):
    ∀p,x p=x (root_ (origin o p)):=by
  rw [cycles,holds_append,holds_append] at ok
  obtain ⟨⟨first,step⟩,last⟩:=ok
  have move (i:Fin h):(x (tip o (o i) i.val)).toNat≤(x (leaf i)).toNat:=
    (link_holds ..).mp (step _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have mono (v:Fin n):Monotone (fun j=>(x (tip o v j)).toNat):=by
    apply monotone_nat_of_le_succ;intro j
    by_cases hj:j<h
    · by_cases own:o ⟨j,hj⟩=v
      · subst v;rw [latest o ⟨j,hj⟩];exact move _
      · simp only [tip,dif_pos hj,if_neg own];exact le_rfl
    · simp only [tip,dif_neg hj];exact le_rfl
  have eq_ (v:Fin n) (i:ℕ) (hi:i≤h):x (tip o v i)=x (root_ v):=by
    have pa:=(link_holds ..).mp (first _ (List.mem_ofFn.mpr ⟨v,rfl⟩))
    have end_:=(link_holds ..).mp (last _ (List.mem_ofFn.mpr ⟨v,rfl⟩))
    have l:=(mono v) (Nat.zero_le i);have r:=(mono v) hi
    change (x (anchor v)).toNat≤_ at l
    have same:=(r.trans end_).antisymm (pa.trans l)
    cases hz:x (tip o v i) <;> cases hv:x (root_ v) <;> simp_all
  rintro (v|v|p)
  · rfl
  · exact eq_ v 0 (Nat.zero_le _)
  · have e:=eq_ (o p) (p.val+1) p.isLt;rw [latest] at e;exact e
theorem uniform (o:Fin h→Fin n) (y:Fin n→Bool):Holds (cycles o) (y∘origin o):=by
  rw [cycles,holds_append,holds_append]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro C hC <;> obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hC <;> rw [link_holds]
  · exact le_rfl
  · change (y (origin o (tip o (o j) j.val))).toNat≤(y (o j)).toNat;rw [tip_owner]
  · change (y (origin o (tip o j h))).toNat≤(y j).toNat;rw [tip_owner]

#print axioms ordered
#print axioms uniform
end Paper7.PermissionOrderedClonePaths
