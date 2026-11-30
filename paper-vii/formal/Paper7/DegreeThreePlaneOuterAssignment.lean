import Paper7.DegreeThreePlaneOuterPrimitives

/-! Each true, unsuppressed drawn site has one permanent atlas name.
The inverse decoder recovers the original variable/slot, clause
address, track, connector, or local exchange vertex. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m) (live:T.Live)

def aHalf (i:Fin (3*m)) (r:Fin 4):Name T:=.left (.cell i ⟨4+r.val,by omega⟩)
def bHalf (i:Fin (3*m)) (r:Fin 4):Name T:=.right (.cell (occurrence T i).1 ⟨12+4*(occurrence T i).2.val+r.val,by have:=(occurrence T i).2.isLt;have:=r.isLt;omega⟩)

def assign:Address T→Name T
  | .base (.inl (v,j))=>if j=0 then .left (.cell (top T live v) 0) else .left (.cell (bottom T live v) 1)
  | .base (.inr (.inl (c,j)))=>.right (.cell c (j.castLE (by decide)))
  | .base (.inr (.inr j))=>.upper ⟨j.val+1,by omega⟩
  | .half false i r=>aHalf T i r
  | .half true i r=>bHalf T i r
  | .inside c v=>.mid (.cell c (v.castLE (by decide)))
  | .pin c r s=>.mid (.pin c r s)

def decode:Name T→Option (Address T)
  | .left (.cell i v)=>if v=0 then some (.base (Base.variable_ (owner T i) 0)) else
      if v=1 then some (.base (Base.variable_ (owner T i) 1)) else if h:4≤v.val then some (.half false i ⟨v.val-4,by omega⟩) else none
  | .right (.cell c v)=>if h:v.val<12 then some (.base (Base.clause c ⟨v.val,h⟩)) else if k:v.val<24 then
      some (.half true ((occurrences T).symm (c,⟨(v.val-12)/4,by omega⟩)) ⟨(v.val-12)%4,Nat.mod_lt _ (by decide)⟩) else none
  | .upper j=>if h:0<j.val ∧ j.val<4 then some (.base (Base.connector ⟨j.val-1,by omega⟩)) else none
  | .mid (.cell c v)=>if h:v.val<40 then some (.inside c ⟨v.val,h⟩) else none
  | .mid (.pin c r s)=>some (.pin c r s)
  | _=>none

theorem decoded (a:Address T):decode T (assign T live a)=some a:=by
  rcases a with v|⟨b,i,r⟩|⟨c,v⟩|⟨c,r,s⟩
  · rcases v with ⟨v,i⟩|(⟨c,j⟩|j)
    · fin_cases i
      · simp [assign,decode,top_owner,Base.variable_]
      · simp [assign,decode,bottom_owner,Base.variable_]
    · simp only [assign,decode,Fin.coe_castLE,dif_pos j.isLt];rfl
    · change (if h:0<j.val+1 ∧ j.val+1<4 then _ else _)=_
      rw [dif_pos (by have:=j.isLt;omega)];rfl
  · cases b with
    | false=>
      have a:(⟨4+r.val,by omega⟩:Fin 8)≠0:=by intro eq;have h:=congrArg Fin.val eq;change 4+r.val=0 at h;omega
      have b:(⟨4+r.val,by omega⟩:Fin 8)≠1:=by intro eq;have h:=congrArg Fin.val eq;change 4+r.val=1 at h;omega
      simp only [assign,aHalf,decode,if_neg a,if_neg b,dif_pos (show 4≤4+r.val by omega),Nat.add_sub_cancel_left]
    | true=>
      let j:=occurrence T i;let v:=12+4*j.2.val+r.val
      have lo:¬v<12:=by dsimp [v];omega
      have hi:v<24:=by dsimp [v];have:=j.2.isLt;have:=r.isLt;omega
      change (if h:v<12 then _ else if k:v<24 then _ else _)=_
      rw [dif_neg lo,dif_pos hi]
      have lane:((⟨(v-12)/4,by omega⟩:Fin 3))=j.2:=by apply Fin.ext;dsimp [v];have:=r.isLt;omega
      have tr:((⟨(v-12)%4,Nat.mod_lt _ (by decide)⟩:Fin 4))=r:=by apply Fin.ext;dsimp [v];have:=r.isLt;omega
      rw [lane,tr];change some (Site.half true ((occurrences T).symm (occurrences T i)) r : Address T)=_
      rw [Equiv.symm_apply_apply]
  · simp only [assign,decode,Fin.coe_castLE,dif_pos v.isLt]
  · rfl

def embedding:Address T↪Name T:=⟨assign T live,fun a b e=>Option.some.inj ((decoded T live a).symm.trans ((congrArg (decode T) e).trans (decoded T live b)))⟩

theorem classified (a:Address T):temp T (assign T live a)↔a.temporary:=by
  rcases a with v|⟨b,i,r⟩|⟨c,v⟩|⟨c,r,s⟩
  · rcases v with ⟨v,j⟩|(⟨c,j⟩|j)
    · fin_cases j
      · change (¬first T (top T live v))↔False
        simp only [iff_false,not_not];apply (starts T live _).mpr;rw [top_owner]
      · change (¬last_ T (bottom T live v))↔False
        simp only [iff_false,not_not];apply (ends T live _).mpr;rw [bottom_owner]
    · change (24≤j.val)↔False;simp only [iff_false];have h:=j.isLt;omega
    · change (((⟨j.val+1,_⟩:Fin 5)=0 ∨ _=4)↔False)
      fin_cases j <;>decide
  · cases b with
    | false=>fin_cases r <;>rfl
    | true=>change (24≤12+4*(occurrence T i).2.val+r.val)↔False;simp only [iff_false];have:=(occurrence T i).2.isLt;have:=r.isLt;omega
  · change (40≤v.val)↔False;simp only [iff_false];have:=v.isLt;omega
  · rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.embedding
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.classified
