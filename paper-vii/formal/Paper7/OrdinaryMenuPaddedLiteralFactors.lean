import Paper7.OrdinaryMenuPaddedLiteralPorts

/-! Local evaluation on every literal wire, including the variable copy
of an unused declared old variable. The copy keeps both choices when
its port fibre is empty. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.LiteralPorts
open DefinitionalCNF OrdinaryMenuThreshold CNFCloning OrdinaryPermissions SourceFormula
open NativeNetwork SourceHost
open scoped Classical BigOperators
variable {X R : Type} [Fintype X] [CommRing R] {k : ℕ} (S : CNF X)
  (sign : Fin k→Bool) (z : FixedClause.Signs S)
local notation "H" => host S sign

def valued (s : FixedClause.Signs S) : Net R :=
  subdivide (sideOwner S) (fun v x=>MvPolynomial.eval (fun i=>(NativeSigns.raw S i s : R)) (NativeSigns.tables S v x))
def extend : FixedClause.Signs H := fun p=>Sum.elim z sign ((positions S sign).symm p)
@[simp] theorem extend_old (p : Position S) : extend S sign z (occurrence S sign p)=z p := by
  change Sum.elim z sign ((positions S sign).symm (positions S sign (.inl p)))=_
  rw [Equiv.symm_apply_apply];rfl
@[simp] theorem extend_new (j : Fin k) : extend S sign z (singleton S sign j)=sign j := by
  change Sum.elim z sign ((positions S sign).symm (positions S sign (.inr j)))=_
  rw [Equiv.symm_apply_apply];rfl

theorem variable_form (v : X) (x : Position S×Bool→Bool) :
    (valued (R:=R) S z).lval (.inl v) x =
      ∑b:Bool,if ∀p:Position S,owner S p=v→x (p,false)=b then 1 else 0 := by
  simp only [valued,subdivide,ofTables,NativeSigns.tables,WireCopies.table,map_sum,apply_ite,
    map_one,map_zero,Subtype.forall]

theorem clause_form (c : Fin S.length) (x : Position S×Bool→Bool) :
    (valued (R:=R) S z).lval (.inr c) x =
      if ∃j:Fin S[c].length,x (⟨c,j⟩,true)=z ⟨c,j⟩ then 1 else 0 := by
  simp only [valued,subdivide,ofTables,NativeSigns.tables,NativeSigns.clause_eval,
    NativeSigns.satisfied,List.any_eq_true,List.mem_ofFn,id_eq]
  have yes : (∃bit:Bool,(∃i:Fin S[c].length,decide (x (⟨c,i⟩,true)=z ⟨c,i⟩)=bit) ∧ bit=true) ↔
      ∃i:Fin S[c].length,x (⟨c,i⟩,true)=z ⟨c,i⟩ := by
    constructor
    · rintro ⟨_,⟨i,rfl⟩,proof⟩
      exact ⟨i,of_decide_eq_true proof⟩
    · rintro ⟨i,proof⟩
      exact ⟨_,⟨i,rfl⟩,decide_eq_true proof⟩
  by_cases live : ∃i:Fin S[c].length,x (⟨c,i⟩,true)=z ⟨c,i⟩
  · rw [if_pos (yes.mpr live),if_pos live]
  · rw [if_neg (mt yes.mp live),if_neg live]

variable (x : Position (host S sign)×Bool→Bool)
theorem test_old (v : X) (b : Bool) :
    (∀p:Position H,owner H p=Sum.inl v→x (p,false)=b) ↔
      ∀p:Position S,owner S p=v→x (occurrence S sign p,false)=b := by
  constructor
  · intro yes p hp
    exact yes _ (by rw [owner_old,hp])
  · intro yes p hp
    obtain ⟨p|j,rfl⟩:=(positions S sign).surjective p
    · apply yes
      simpa only [old,owner_old,Sum.inl.injEq] using hp
    · simp only [fresh,owner_new,Sum.inr_ne_inl] at hp

theorem test_new (j : Fin k) (b : Bool) :
    (∀p:Position H,owner H p=Sum.inr j→x (p,false)=b) ↔ x (singleton S sign j,false)=b := by
  constructor
  · intro yes
    exact yes _ (owner_new S sign j)
  · intro yes p hp
    obtain ⟨p|i,rfl⟩:=(positions S sign).surjective p
    · simp only [old,owner_old,Sum.inl_ne_inr] at hp
    · have eq_ : i=j := by simpa only [fresh,owner_new,Sum.inr.injEq] using hp
      subst i
      exact yes

theorem test_clause (c : Fin S.length) :
    (∃j:Fin H[clause S sign c].length,
      x (⟨clause S sign c,j⟩,true)=extend S sign z ⟨clause S sign c,j⟩) ↔
      ∃j:Fin S[c].length,x (occurrence S sign ⟨c,j⟩,true)=z ⟨c,j⟩ := by
  constructor
  · rintro ⟨j,hj⟩
    let i : Fin S[c].length := ⟨j.val,by simpa only [original_clause,List.length_map] using j.isLt⟩
    refine ⟨i,?_⟩
    change x (occurrence S sign ⟨c,i⟩,true)=extend S sign z (occurrence S sign ⟨c,i⟩) at hj
    simpa only [extend_old] using hj
  · rintro ⟨j,hj⟩
    refine ⟨(occurrence S sign ⟨c,j⟩).2,?_⟩
    change x (occurrence S sign ⟨c,j⟩,true)=extend S sign z (occurrence S sign ⟨c,j⟩)
    simpa only [extend_old] using hj

theorem test_singleton (j : Fin k) :
    (∃i:Fin H[appended S sign j].length,
      x (⟨appended S sign j,i⟩,true)=extend S sign z ⟨appended S sign j,i⟩) ↔
      x (singleton S sign j,true)=sign j := by
  constructor
  · rintro ⟨i,hi⟩
    have bound : i.val<1 := by simpa only [appended_row,List.length_singleton] using i.isLt
    have only : i=(singleton S sign j).2 := Fin.ext (by change i.val=0;omega)
    subst i
    change x (singleton S sign j,true)=extend S sign z (singleton S sign j) at hi
    simpa only [extend_new] using hi
  · intro yes
    refine ⟨(singleton S sign j).2,?_⟩
    change x (singleton S sign j,true)=extend S sign z (singleton S sign j)
    simpa only [extend_new] using yes

end Paper7.OrdinaryMenuCore.Padded.LiteralPorts
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.variable_form
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.clause_form
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.test_clause
