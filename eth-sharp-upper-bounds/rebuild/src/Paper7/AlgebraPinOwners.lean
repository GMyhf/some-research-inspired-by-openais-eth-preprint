import Paper7.AlgebraPhysicalPinShape
import Paper7.AlgebraSwitchWitness

/-! Each literal input has a distinct, unique scalar location in the
fixed ordered ordinary formula, including after occurrence cloning. -/

namespace Paper7.PinOwners
open DefinitionalCNF OrdinaryPermissions FixedClause
open scoped Classical BigOperators
variable {V I:Type} [Fintype I]

def unary : Clause (V⊕I)→Option I
  | [(Sum.inr i,_)]=>some i
  | _=>none

omit [Fintype I] in
private theorem old (c:Clause V) : unary (I:=I) (c.map (fun l=>(Sum.inl (β:=I) l.1,l.2)))=none := by
  cases c with
  | nil=>rfl
  | cons l c=>cases c <;> rfl

theorem unary_count (F:CNF V) (q:I→V) (w s:I→Bool) (i:I) :
    (add F q w s).countP (fun c=>decide (unary c=some i))=1 := by
  classical
  have base:(rename (Sum.inl (β:=I)) F).countP (fun c=>decide (unary c=some i))=0:=by
    apply List.countP_eq_zero.mpr;intro c hc
    obtain ⟨l,_,rfl⟩:=List.mem_map.mp hc
    simp only [old,reduceCtorEq,decide_false,Bool.false_eq_true,not_false_eq_true]
  have gate (j:I) : (gates (q j) j (w j) (s j)).countP (fun c=>decide (unary c=some i))=
      if j=i then 1 else 0 :=by by_cases h:j=i <;> simp [gates,unary,h]
  rw [add,List.countP_append,base,zero_add,enumerate,List.countP_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,gate]
  have eq (j:Fin (Fintype.card I)) : (Fintype.equivFin I).symm j=i ↔ j=Fintype.equivFin I i :=
    (Fintype.equivFin I).symm_apply_eq
  simp [eq]

noncomputable def Source (F:CNF V) (q:I→V) (w s:I→Bool) (i:I) :=
  {c:Fin (add F q w s).length // unary ((add F q w s).get c)=some i}
noncomputable instance (F:CNF V) (q:I→V) (w s:I→Bool) (i:I) : Fintype (Source F q w s i) :=
  inferInstanceAs (Fintype {c:Fin (add F q w s).length // unary ((add F q w s).get c)=some i})

theorem owner_count (F:CNF V) (q:I→V) (w s:I→Bool) (i:I) : Fintype.card (Source F q w s i)=1 := by
  classical
  change Fintype.card {c:Fin (add F q w s).length // unary ((add F q w s).get c)=some i}=1
  rw [←unary_count F q w s i,←MixedDraw.index_count,Fintype.card_subtype]
  calc
    _=∑j:Fin (add F q w s).length,if unary ((add F q w s).get j)=some i then (1:ℕ) else 0 := by rw [←Finset.sum_filter];simp
    _=_ := by apply Finset.sum_congr rfl;intro j _;generalize (add F q w s).get j=c;by_cases hp:unary c=some i <;> simp [hp]

noncomputable def unique_owner (F:CNF V) (q:I→V) (w s:I→Bool) (i:I) : Unique (Source F q w s i) :=
  (Fintype.card_eq_one_iff_nonempty_unique.mp (owner_count F q w s i)).some

noncomputable def pin (F:CNF V) (q:I→V) (w s:I→Bool) : I ↪ Fin (add F q w s).length where
  toFun i:=((unique_owner F q w s i).default).val
  inj' i j h:=by
    have e:=((unique_owner F q w s i).default).property
    have f:=((unique_owner F q w s j).default).property
    exact Option.some.inj (e.symm.trans ((congrArg (fun z=>unary ((add F q w s).get z)) h).trans f))

theorem located (F:CNF V) (q:I→V) (w s:I→Bool) (i:I) (c:Fin (add F q w s).length) :
    unary ((add F q w s).get c)=some i ↔ c=pin F q w s i := by
  constructor
  · intro h;exact congrArg Subtype.val ((unique_owner F q w s i).uniq ⟨c,h⟩)
  · rintro rfl;exact ((unique_owner F q w s i).default).property

omit [Fintype I] in
theorem shade_at (s:I→Bool) (c:Clause (V⊕I)) (j:Fin c.length) :
    HCPermissions.shade s c (c.get j)=(unary c).elim (c.get j).2 s := by
  cases c with
  | nil=>exact Fin.elim0 j
  | cons l t=>
    cases t with
    | nil=>
      have hh:j.val=0:=by have hj:j.val<1:=j.isLt;omega
      have jr:j=(⟨0,by simp⟩:Fin [l].length):=Fin.ext hh;subst j
      rcases l with ⟨u,b⟩;cases u <;> rfl
    | cons t ts=>simp [HCPermissions.shade,unary]

#print axioms unary_count
#print axioms owner_count
#print axioms pin
#print axioms located
#print axioms shade_at
end Paper7.PinOwners
