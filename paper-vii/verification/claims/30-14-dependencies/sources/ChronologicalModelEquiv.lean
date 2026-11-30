import ChronologicalConcrete

/-! Construct the actual model restriction and lift. The finite-fiber
certificate names only the successor graph properties still required;
it neither assumes correctness of the whole count nor equates weighted
words for distinct clone orders. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open Paper7.DiagonalCompose.MeasuredEdges
open scoped Classical
attribute [local instance] Classical.propDecidable

structure FiberCycles (q : SignedThree) : Prop where
  own : ∀i,ownerId q (step q i)=ownerId q i
  fromRoot : ∀i,∃j,(step q)^[j] (rootId q (ownerId q i))=i
  toRoot : ∀i,∃j,(step q)^[j] i=rootId q (ownerId q i)

def project (q : SignedThree) (a : Carrier q→Bool) : Fin q.n→Bool :=
  fun v=>a (rootId q v)
def lift (q : SignedThree) (a : Fin q.n→Bool) : Carrier q→Bool :=
  fun i=>a (ownerId q i)

theorem old_clause_value (q : SignedThree) (a : Carrier q→Bool) (z : Fin q.n→Bool)
    (agrees : ∀p : Position q.cnf, a (copyId q p)=z (owner q.cnf p)) (c : Fin q.cnf.length) :
    clauseValue a (oldClause q c)=clauseValue z q.cnf[c] := by
  apply Bool.eq_iff_iff.mpr
  simp only [clauseValue,List.any_eq_true,oldClause,List.mem_ofFn]
  have point (j : Fin q.cnf[c].length) :
      literalValue a (copyId q ⟨c,j⟩,q.cnf[c][j].2) = literalValue z q.cnf[c][j] := by
    change (if q.cnf[c][j].2 then a (copyId q ⟨c,j⟩) else !a (copyId q ⟨c,j⟩)) = _
    rw [agrees ⟨c,j⟩]
    rfl
  constructor
  · rintro ⟨_,⟨j,rfl⟩,truth⟩
    exact ⟨_,List.getElem_mem j.isLt,(point j).symm.trans truth⟩
  · rintro ⟨v,mem,truth⟩
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
    refine ⟨_,⟨⟨j,hj⟩,rfl⟩,(point ⟨j,hj⟩).trans ?_⟩
    exact (congrArg (literalValue z) e).trans truth

theorem step_true (q : SignedThree) (a : Carrier q→Bool) (yes : Holds (concrete q) a)
    (i : Carrier q) (h : a i=true) : a (step q i)=true := by
  have m : cycle q i∈concrete q := List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have c := yes (cycle q i) m
  simpa [cycle,clauseValue,literalValue,h] using c

theorem iterate_true (q : SignedThree) (a : Carrier q→Bool) (yes : Holds (concrete q) a)
    (j : Nat) (i : Carrier q) (h : a i=true) : a ((step q)^[j] i)=true := by
  induction j with
  | zero => simpa only [Function.iterate_zero,id_eq] using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact step_true q a yes _ ih

theorem values_constant (q : SignedThree) (C : FiberCycles q)
    (a : Carrier q→Bool) (yes : Holds (concrete q) a) (i : Carrier q) :
    a i=project q a (ownerId q i) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨j,reach⟩:=C.toRoot i
    have v := iterate_true q a yes j i h
    rwa [reach] at v
  · intro h
    obtain ⟨j,reach⟩:=C.fromRoot i
    have v := iterate_true q a yes j (rootId q (ownerId q i)) h
    rwa [reach] at v

theorem lift_holds (q : SignedThree) (C : FiberCycles q)
    (a : Fin q.n→Bool) (yes : Holds q.cnf a) : Holds (concrete q) (lift q a) := by
  intro l h
  rcases List.mem_append.mp h with old_ | new_
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp old_
    rw [old_clause_value q (lift q a) a (fun p=>congrArg a (copy_owner q p))]
    exact yes _ (List.getElem_mem j.isLt)
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp new_
    simp only [cycle,clauseValue,List.any_cons,List.any_nil,literalValue,lift,C.own,
      Bool.false_eq_true,if_false,if_true,Bool.or_false]
    cases a (ownerId q j) <;> rfl

theorem project_holds (q : SignedThree) (C : FiberCycles q)
    (a : Carrier q→Bool) (yes : Holds (concrete q) a) : Holds q.cnf (project q a) := by
  intro l h
  obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp h
  let c : Fin q.cnf.length:=⟨j,hj⟩
  have picked := yes (oldClause q c) (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨c,rfl⟩)))
  have eq := old_clause_value q a (project q a) (fun p=>
    (values_constant q C a yes (copyId q p)).trans (congrArg (project q a) (copy_owner q p))) c
  exact eq.symm.trans picked

def assignments (q : SignedThree) (C : FiberCycles q) :
    {x : Fin q.n→Bool // Holds q.cnf x} ≃ {x : Carrier q→Bool // Holds (concrete q) x} where
  toFun x := ⟨lift q x.val,lift_holds q C x.val x.property⟩
  invFun x := ⟨project q x.val,project_holds q C x.val x.property⟩
  left_inv x := by apply Subtype.ext;funext v; exact congrArg x.val (root_owner q v)
  right_inv x := by apply Subtype.ext;funext v; exact (values_constant q C x.val x.property v).symm

theorem exact_model_count (q : SignedThree) (C : FiberCycles q) :
    Fintype.card {x : Carrier q→Bool // Holds (concrete q) x} =
    Fintype.card {x : Fin q.n→Bool // Holds q.cnf x} :=
  Fintype.card_congr (assignments q C).symm

#print axioms old_clause_value
#print axioms values_constant
#print axioms assignments
#print axioms exact_model_count
end Paper7.DiagonalCompose.ChronologicalConcrete
