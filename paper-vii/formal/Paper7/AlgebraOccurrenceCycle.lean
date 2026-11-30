import Paper7.AlgebraPermissionFormula

/-! The ordinary source's economical degree-three occurrence
cloning. Exactly one new Boolean variable is created per literal
position. Singleton variables need no binary clause. -/

namespace Paper7.OccurrenceCycle

open DefinitionalCNF CNFCloning OrdinaryPermissions Finset
open scoped BigOperators Classical

variable {V:Type} [Fintype V] (F:CNF V)

abbrev Copy := (v:V) × Fin (count F v)

noncomputable def name : Position F ≃ Copy F :=
  (Equiv.sigmaFiberEquiv (owner F)).symm.trans (Equiv.sigmaCongrRight (fun v=>Fintype.equivFin (Fiber F v)))

omit [Fintype V] in
theorem owner_name (p:Position F) : (name F p).1=owner F p := rfl

noncomputable def rotate : Equiv.Perm (Copy F) := Equiv.sigmaCongrRight (fun v=>finRotate (count F v))

noncomputable def source : CNF (Copy F) :=
  List.ofFn (fun c:Fin F.length=>List.ofFn (fun j:Fin F[c].length=>(name F ⟨c,j⟩,F[c][j].2)))

noncomputable def block (c:Copy F) : CNF (Copy F) :=
  if 1<count F c.1 then [[(c,false),(rotate F c,true)]] else []

noncomputable def implications := enumerate (block F)
noncomputable def cloned := source F++implications F

omit [Fintype V] in
theorem singleton_rotate (c:Copy F) (h:count F c.1≤1) : rotate F c=c := by
  rcases c with ⟨v,i⟩
  change (⟨v,finRotate (count F v) i⟩:Copy F)=⟨v,i⟩
  congr 1
  apply Fin.ext
  have hi:=i.isLt;have hj:=(finRotate (count F v) i).isLt
  change count F v≤1 at h;omega

omit [Fintype V] in
theorem block_ok (x:Copy F→Bool) (c:Copy F) :
    Holds (block F c) x ↔ (x c=true→x (rotate F c)=true) := by
  by_cases h:1<count F c.1
  · simp only [block,if_pos h,Holds,List.mem_singleton,forall_eq,clauseValue,List.any_cons,List.any_nil,Bool.or_false,literalValue]
    cases a:x c <;> cases b:x (rotate F c) <;> decide
  · rw [singleton_rotate F c (by omega)];simp [block,h,Holds]

theorem rotate_constant {n:ℕ} (f:Fin n→Bool) (h:∀i,f i=f (finRotate n i)) :
    ∀i j,f i=f j := by
  cases n with
  | zero => intro i;exact Fin.elim0 i
  | succ n =>
    have all (i:Fin (n+1)): f i=f 0 := by
      induction i using Fin.induction with
      | zero=>rfl
      | succ i ih=>exact ((h i.castSucc).trans (congrArg f (finRotate_of_lt i.isLt))).symm.trans ih
    exact fun i j=>(all i).trans (all j).symm

theorem equal_fiber (x:Copy F→Bool) (h:Holds (implications F) x) :
    ∀v (i j:Fin (count F v)),x ⟨v,i⟩=x ⟨v,j⟩ := by
  have step (c:Copy F):x c=true→x (rotate F c)=true:=(block_ok F x c).mp ((forall_blocks _ _).mp h c)
  have le (c:Copy F):(x c).toNat≤(x (rotate F c)).toNat := by cases e:x c <;> simp [step c,e]
  have eqsum:(∑c,(x c).toNat)=∑c,(x (rotate F c)).toNat:=(Equiv.sum_comp (rotate F) (fun c=>(x c).toNat)).symm
  have every (c:Copy F): x c=x (rotate F c) := by
    have := (sum_eq_sum_iff_of_le (fun c _=>le c)).mp eqsum c (mem_univ _)
    cases a:x c <;> cases b:x (rotate F c) <;> simp_all
  intro v;exact rotate_constant (fun i=>x ⟨v,i⟩) (fun i=>every ⟨v,i⟩)

omit [Fintype V] in
theorem source_restore : rename (fun c:Copy F=>c.1) (source F)=F := by
  simp [rename,source,List.map_ofFn,Function.comp_def,owner_name,owner]

omit [Fintype V] in
theorem restore (x:V→Bool) : Holds (source F) (fun c=>x c.1) ↔ Holds F x := by
  have h:=holds_rename (fun c:Copy F=>c.1) (source F) x
  rw [source_restore] at h;exact h.symm

theorem all_same (x:V→Bool) : Holds (implications F) (fun c=>x c.1) := by
  apply (forall_blocks _ _).mpr;intro c;apply (block_ok _ _ _).mpr;exact id

noncomputable def modelEquiv (used:∀v,0<count F v) : model (cloned F) ≃ model F where
  toFun x:=
    let h:=(holds_append ..).mp x.property
    let g:V→Bool:=fun v=>x.val ⟨v,⟨0,used v⟩⟩
    have eq:(fun c:Copy F=>g c.1)=x.val:=funext (fun c=>equal_fiber F x.val h.2 c.1 _ c.2)
    ⟨g,(restore F g).mp (by rw [eq];exact h.1)⟩
  invFun y:=⟨(fun c=>y.val c.1),(holds_append ..).mpr ⟨(restore F y.val).mpr y.property,all_same F _⟩⟩
  left_inv x:=by apply Subtype.ext;funext c;exact equal_fiber F x.val ((holds_append ..).mp x.property).2 c.1 _ c.2
  right_inv _:=rfl

theorem copy_count : Fintype.card (Copy F)=lengthSum F := by
  rw [←Fintype.card_congr (name F),Fintype.card_sigma]
  simp only [lengthSum,Fintype.card_fin,←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map F List.length)

omit [Fintype V] in
theorem source_positions : lengthSum (source F)=lengthSum F := by
  simp only [source,lengthSum,List.map_ofFn,Function.comp_def,List.length_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map F List.length)

#print axioms modelEquiv
#print axioms equal_fiber
#print axioms copy_count
#print axioms source_positions

end Paper7.OccurrenceCycle
