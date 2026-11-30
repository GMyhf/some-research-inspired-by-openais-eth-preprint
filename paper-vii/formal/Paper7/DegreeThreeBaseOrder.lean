import Paper7.DegreeThreeClauseLocal
import Paper7.GlobalParitySortedCycle

/-! A canonical spanning order of the variable blocks, the genuine
twelve-vertex clause paths, and three forced closing vertices. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv Equiv.Perm
open scoped Classical

def clauseOrder (j:Fin 3):Perm (Fin 12):=match j.val with
  | 0=>{
      toFun:=![0,6,11,10,9,8,7,1,2,3,4,5]
      invFun:=![0,7,8,9,10,11,1,6,5,4,3,2]
      left_inv:=by decide
      right_inv:=by decide}
  | 1=>{
      toFun:=![0,1,2,8,7,6,11,10,9,3,4,5]
      invFun:=![0,1,2,9,10,11,5,4,3,8,7,6]
      left_inv:=by decide
      right_inv:=by decide}
  | _=>{
      toFun:=![0,1,2,3,4,10,9,8,7,6,11,5]
      invFun:=![0,1,2,3,4,11,9,8,7,6,5,10]
      left_inv:=by decide
      right_inv:=by decide}

theorem order_first (j:Fin 3):clauseOrder j 0=0:=by fin_cases j <;>rfl
theorem order_last (j:Fin 3):clauseOrder j 11=5:=by fin_cases j <;>rfl

abbrev Vertex (n m:ℕ):=(Fin n×Fin 2)⊕((Fin m×Fin 12)⊕Fin 3)
def N (n m:ℕ):=n*2+(m*12+3)
instance (n m:ℕ):NeZero (N n m):=⟨by unfold N;omega⟩
def variable_ {n m:ℕ} (v:Fin n) (i:Fin 2):Vertex n m:=.inl (v,i)
def clause {n m:ℕ} (c:Fin m) (i:Fin 12):Vertex n m:=.inr (.inl (c,i))
def connector {n m:ℕ} (i:Fin 3):Vertex n m:=.inr (.inr i)

def ids (n m:ℕ):Vertex n m≃Fin (N n m):=
  ((finProdFinEquiv.sumCongr (finProdFinEquiv.sumCongr (Equiv.refl (Fin 3)))).trans
    ((Equiv.refl (Fin (n*2))).sumCongr finSumFinEquiv)).trans finSumFinEquiv

theorem id_variable {n m:ℕ} (v:Fin n) (i:Fin 2):
    (ids n m (variable_ v i)).val=i.val+2*v.val:=rfl
theorem id_clause {n m:ℕ} (c:Fin m) (i:Fin 12):
    (ids n m (clause c i)).val=n*2+(i.val+12*c.val):=rfl
theorem id_connector {n m:ℕ} (i:Fin 3):
    (ids n m (connector i)).val=n*2+(m*12+i.val):=rfl

variable {n m:ℕ}
def rename (choice:Fin m→Fin 3):Perm (Vertex n m) where
  toFun
    | .inl v=>.inl v
    | .inr (.inl (c,i))=>clause c (clauseOrder (choice c) i)
    | .inr (.inr i)=>connector i
  invFun
    | .inl v=>.inl v
    | .inr (.inl (c,i))=>clause c ((clauseOrder (choice c)).symm i)
    | .inr (.inr i)=>connector i
  left_inv:=by
    rintro (v|(⟨c,i⟩|i))
    · rfl
    · change clause c ((clauseOrder (choice c)).symm (clauseOrder (choice c) i))=clause c i
      rw [symm_apply_apply]
    · rfl
  right_inv:=by
    rintro (v|(⟨c,i⟩|i))
    · rfl
    · change clause c (clauseOrder (choice c) ((clauseOrder (choice c)).symm i))=clause c i
      rw [apply_symm_apply]
    · rfl

@[simp] theorem rename_variable (choice:Fin m→Fin 3) (v:Fin n) (i:Fin 2):
    rename choice (variable_ v i)=variable_ v i:=rfl
@[simp] theorem rename_clause (choice:Fin m→Fin 3) (c:Fin m) (i:Fin 12):
    rename (n:=n) choice (clause c i)=clause c (clauseOrder (choice c) i):=rfl
@[simp] theorem rename_connector (choice:Fin m→Fin 3) (i:Fin 3):
    rename (n:=n) choice (connector i)=connector i:=rfl

def next (choice:Fin m→Fin 3):Perm (Vertex n m):=
  (rename choice).permCongr ((ids n m).symm.permCongr (finRotate (N n m)))

theorem spanning (choice:Fin m→Fin 3):(next (n:=n) choice).IsCycleOn Set.univ:=
  GlobalParitySortedCycle.relabel _ _ (GlobalParitySortedCycle.relabel _ _ (RootedWalk.rotation_spans _))

theorem on_name (choice:Fin m→Fin 3) (x:Vertex n m):
    next choice (rename choice x)=rename choice ((ids n m).symm (finRotate (N n m) (ids n m x))):=by
  rw [next,Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.permCongr_apply]
  rfl

theorem adjacent (choice:Fin m→Fin 3) (x y:Vertex n m)
    (step:(ids n m y).val=(ids n m x).val+1):
    next choice (rename choice x)=rename choice y:=by
  have bound:(ids n m x).val<n*2+(m*12+2):=by
    have h:=(ids n m y).isLt
    dsimp only [N] at h
    omega
  have rotate:finRotate (N n m) (ids n m x)=ids n m y:=by
    have h:=finRotate_of_lt bound
    change finRotate (N n m) (⟨(ids n m x).val,_⟩:Fin (N n m))= _ at h
    exact h.trans (Fin.ext step.symm)
  rw [on_name,rotate,Equiv.symm_apply_apply]

theorem variable_next (choice:Fin m→Fin 3) (v:Fin n):next choice (variable_ v 0)=variable_ v 1:=by
  exact adjacent choice (variable_ v 0) (variable_ v 1) (by rw [id_variable,id_variable];omega)

theorem clause_next (choice:Fin m→Fin 3) (c:Fin m) (i:Fin 11):
    next (n:=n) choice (clause c (clauseOrder (choice c) i.castSucc))=
      clause c (clauseOrder (choice c) i.succ):=by
  exact adjacent choice (clause c i.castSucc) (clause c i.succ) (by rw [id_clause,id_clause];simp;omega)

def afterVariable (v:Fin n):Vertex n m:=
  if h:v.val+1<n then variable_ ⟨v.val+1,h⟩ 0
  else if h:0<m then clause ⟨0,h⟩ 0 else connector 0

def afterClause (c:Fin m):Vertex n m:=
  if h:c.val+1<m then clause ⟨c.val+1,h⟩ 0 else connector 0

theorem variable_exit (choice:Fin m→Fin 3) (v:Fin n):
    next choice (variable_ v 1)=afterVariable v:=by
  unfold afterVariable
  split_ifs with more has
  · exact adjacent choice (variable_ v 1) (variable_ ⟨v.val+1,more⟩ 0)
      (by rw [id_variable,id_variable];simp;omega)
  · have h:=adjacent choice (variable_ v 1) (clause ⟨0,has⟩ 0)
      (by rw [id_variable,id_clause];simp;have:=v.isLt;omega)
    simpa only [rename_variable,rename_clause,order_first] using h
  · have z:m=0:=by omega
    exact adjacent choice (variable_ v 1) (connector 0)
      (by rw [id_variable,id_connector];simp only [Fin.val_zero];rw [z];have:=v.isLt;omega)

theorem clause_exit (choice:Fin m→Fin 3) (c:Fin m):
    next (n:=n) choice (clause c 5)=afterClause c:=by
  unfold afterClause
  split_ifs with more
  · have h:=adjacent (n:=n) choice (clause c 11) (clause ⟨c.val+1,more⟩ 0)
      (by rw [id_clause,id_clause];simp;omega)
    simpa only [rename_clause,order_first,order_last] using h
  · have h:=adjacent (n:=n) choice (clause c 11) (connector 0)
      (by rw [id_clause,id_connector];simp only [Fin.val_zero];have:=c.isLt;omega)
    simpa only [rename_clause,rename_connector,order_last] using h

theorem connector_next (choice:Fin m→Fin 3) (i:Fin 2):
    next (n:=n) choice (connector i.castSucc)=connector i.succ:=by
  exact adjacent choice (connector i.castSucc) (connector i.succ) (by rw [id_connector,id_connector];simp;omega)

theorem first_fixed (choice:Fin m→Fin 3):rename choice ((ids n m).symm 0)=(ids n m).symm 0:=by
  generalize eq:(ids n m).symm 0=x
  cases x with
  | inl v=>rfl
  | inr x=>
    cases x with
    | inr i=>rfl
    | inl ci=>
      rcases ci with ⟨c,i⟩
      have at_:=congrArg Fin.val ((ids n m).apply_symm_apply 0)
      rw [eq] at at_
      change n*2+(i.val+12*c.val)=0 at at_
      have zero:i=0:=Fin.ext (by omega)
      subst i
      change clause c (clauseOrder (choice c) 0)=clause c 0
      rw [order_first]

theorem connector_last (choice:Fin m→Fin 3):
    next choice (connector 2)=(ids n m).symm 0:=by
  change next choice (rename choice (connector 2))= _
  rw [on_name]
  have last:ids n m (connector 2)=Fin.last (n*2+(m*12+2)):=by apply Fin.ext;rfl
  rw [last,show finRotate (N n m) (Fin.last (n*2+(m*12+2)))=0 from finRotate_last,first_fixed]

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.spanning
#print axioms Paper7.DegreeThreeHamiltonian.Base.clause_next
