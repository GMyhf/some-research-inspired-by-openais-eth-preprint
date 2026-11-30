import Paper7.DegreeThreeExactTable

/-! Forced two-variable blocks within the original positive exact-one input. Row and variable names remain ordinal so its ordinary one-hot table can be printed. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RegularRows
open DegreeThreeHamiltonian
open scoped BigOperators Classical
variable {n m:ℕ}

def oldVar (q:ℕ) (v:Fin n):Fin (n+2*q):=⟨2*q+v.val,by omega⟩
def base (u:Fin q):=2*(q-1-u.val)
def freshVar (n:ℕ) (u:Fin q) (high:Bool):Fin (n+2*q):=⟨base u+high.toNat,by
  unfold base;have h:=u.isLt;cases high <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega⟩
def oldRow (q:ℕ) (c:Fin m):Fin (m+q):=Fin.castAdd q c
def freshRow (m:ℕ) (u:Fin q):Fin (m+q):=Fin.natAdd m u

def pad (T:ExactTable n m) (q:ℕ):ExactTable (n+2*q) (m+q) where
  owner c j:=if h:c.val<m then oldVar q (T.owner ⟨c.val,h⟩ j)
    else freshVar n ⟨c.val-m,by have:=c.isLt;omega⟩ (decide (j.val=0))

theorem old_owner (T:ExactTable n m) (q:ℕ) (c:Fin m) (j:Fin 3):
    (pad T q).owner (oldRow q c) j=oldVar q (T.owner c j):=by
  change (if h:c.val<m then _ else _)=_
  rw [dif_pos c.isLt];rfl

theorem fresh_owner (T:ExactTable n m) (u:Fin q) (j:Fin 3):
    (pad T q).owner (freshRow m u) j=freshVar n u (decide (j.val=0)):=by
  change (if h:m+u.val<m then _ else _)=_
  rw [dif_neg (by omega)]
  apply congrArg (fun v:Fin q=>freshVar n v (decide (j.val=0)))
  exact Fin.ext (Nat.add_sub_cancel_left m u.val)

private theorem fresh_coordinates {q:ℕ} (v:Fin (n+2*q)) (small:v.val<2*q):
    ∃u:Fin q,∃b:Bool,v=freshVar n u b:=by
  let u:Fin q:=⟨q-1-v.val/2,by omega⟩
  by_cases even:v.val%2=0
  · exact ⟨u,false,Fin.ext (by change v.val=2*(q-1-(q-1-v.val/2))+0;omega)⟩
  · exact ⟨u,true,Fin.ext (by change v.val=2*(q-1-(q-1-v.val/2))+1;omega)⟩

private theorem old_coordinates {q:ℕ} (v:Fin (n+2*q)) (large:2*q≤v.val):∃a:Fin n,v=oldVar q a:=by
  refine ⟨⟨v.val-2*q,by have:=v.isLt;omega⟩,Fin.ext ?_⟩
  change v.val=2*q+(v.val-2*q);omega

theorem live (T:ExactTable n m) (q:ℕ) (all_:T.Live):(pad T q).Live:=by
  intro v
  by_cases small:v.val<2*q
  · obtain ⟨u,b,rfl⟩:=fresh_coordinates v small
    cases b with
    | false=>exact ⟨freshRow m u,1,fresh_owner T u 1⟩
    | true=>exact ⟨freshRow m u,0,fresh_owner T u 0⟩
  · obtain ⟨a,rfl⟩:=old_coordinates v (Nat.le_of_not_gt small)
    obtain ⟨c,j,hit⟩:=all_ a
    exact ⟨oldRow q c,j,(old_owner T q c j).trans (congrArg (oldVar q) hit)⟩

def extend (q:ℕ) (x:Fin n→Bool) (v:Fin (n+2*q)):Bool:=
  if h:v.val<2*q then decide (v.val%2=1) else x ⟨v.val-2*q,by have:=v.isLt;omega⟩
private theorem extend_old (q:ℕ) (x:Fin n→Bool) (v:Fin n):extend q x (oldVar q v)=x v:=by
  change (if h:2*q+v.val<2*q then _ else _)=_
  rw [dif_neg (by omega)];exact congrArg x (Fin.ext (Nat.add_sub_cancel_left _ _))
private theorem extend_fresh (x:Fin n→Bool) (u:Fin q) (b:Bool):extend q x (freshVar n u b)=b:=by
  have uLt:=u.isLt
  cases b <;>unfold extend <;>change (if _h:2*(q-1-u.val)+_ < 2*q then _ else _)=_ <;>rw [dif_pos (by simp only [Bool.toNat_false,Bool.toNat_true];omega)]
  · apply decide_eq_false;change ¬(2*(q-1-u.val)+0)%2=1;omega
  · apply decide_eq_true;change (2*(q-1-u.val)+1)%2=1;omega

private theorem single (a b:Bool):
    (∑j:Fin 3,(if j.val=0 then a else b).toNat)=1 ↔ a=true ∧ b=false:=by cases a <;>cases b <;>decide

private theorem row_holds (T:ExactTable n m) (y:Fin (n+2*q)→Bool) (u:Fin q):
    (∑j:Fin 3,(y ((pad T q).owner (freshRow m u) j)).toNat)=1 ↔
      y (freshVar n u true)=true ∧ y (freshVar n u false)=false:=by
  rw [←single]
  apply Iff.of_eq;apply congrArg (·=1);apply Finset.sum_congr rfl;intro j _
  rw [fresh_owner];by_cases h:j.val=0 <;>simp only [h,decide_true,decide_false,if_true,if_false]

theorem preserved (T:ExactTable n m) (q:ℕ) (x:Fin n→Bool) (good:T.Holds x):(pad T q).Holds (extend q x):=by
  intro c
  by_cases hc:c.val<m
  · let d:Fin m:=⟨c.val,hc⟩
    have ident:c=oldRow q d:=Fin.ext rfl
    rw [ident];simpa only [old_owner,extend_old] using good d
  · let u:Fin q:=⟨c.val-m,by have:=c.isLt;omega⟩
    have ident:c=freshRow m u:=Fin.ext (by change c.val=m+(c.val-m);omega)
    rw [ident];exact (row_holds T _ u).mpr ⟨extend_fresh x u true,extend_fresh x u false⟩

def models (T:ExactTable n m) (q:ℕ):(pad T q).Models≃T.Models where
  toFun y:=⟨fun v=>y.val (oldVar q v),fun c=>by simpa only [old_owner] using y.property (oldRow q c)⟩
  invFun x:=⟨extend q x.val,preserved T q x.val x.property⟩
  left_inv y:=by
    apply Subtype.ext;funext v
    by_cases small:v.val<2*q
    · obtain ⟨u,b,rfl⟩:=fresh_coordinates v small
      change extend q _ (freshVar n u b)=_;rw [extend_fresh]
      have forced:=(row_holds T y.val u).mp (y.property (freshRow m u))
      cases b with
      | false=>exact forced.2.symm
      | true=>exact forced.1.symm
    · obtain ⟨a,rfl⟩:=old_coordinates v (Nat.le_of_not_gt small)
      exact extend_old q _ a
  right_inv x:=by apply Subtype.ext;funext v;exact extend_old q x.val v

#print axioms live
#print axioms models
end Paper7.OrdinaryMenuDiagonal.RegularRows
