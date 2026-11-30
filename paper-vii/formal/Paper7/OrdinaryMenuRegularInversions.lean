import Paper7.OrdinaryMenuRegularRows

/-! The chronological crossing pairs of the live padded exact-one table consist of the original pairs and precisely the last two positions of each forced row. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RegularRows
open DegreeThreeHamiltonian
open scoped Classical
abbrev Position (m:ℕ):=Fin m×Fin 3
def address (x:Position m):=3*x.1.val+x.2.val
def Crosses (T:ExactTable n m) (p:Position m×Position m):Prop:=
  address p.1<address p.2 ∧ T.owner p.1.1 p.1.2≤T.owner p.2.1 p.2.2
abbrev Crossed (T:ExactTable n m):={p:Position m×Position m//Crosses T p}
private def oldPos (q:ℕ) (x:Position m):Position (m+q):=(oldRow q x.1,x.2)
private theorem original (T:ExactTable n m) (q:ℕ) (v w:Position m):
    Crosses (pad T q) (oldPos q v,oldPos q w) ↔ Crosses T (v,w):=by
  change (address v<address w ∧ (pad T q).owner (oldRow q v.1) v.2≤(pad T q).owner (oldRow q w.1) w.2) ↔ _
  rw [old_owner,old_owner]
  change (_ ∧ 2*q+(T.owner v.1 v.2).val≤2*q+(T.owner w.1 w.2).val) ↔ (_ ∧ _)
  simp only [Nat.add_le_add_iff_left];rfl

private def embed (T:ExactTable n m) (q:ℕ):Crossed T⊕Fin q→Crossed (pad T q)
  | .inl v=>⟨(oldPos q v.val.1,oldPos q v.val.2),(original T q _ _).mpr v.property⟩
  | .inr u=>⟨((freshRow m u,1),(freshRow m u,2)),by
    constructor
    · change 3*(m+u.val)+1<3*(m+u.val)+2;omega
    · rw [fresh_owner,fresh_owner];rfl⟩

private theorem row_cases (x:Fin (m+q)):(∃c:Fin m,x=oldRow q c) ∨ ∃u:Fin q,x=freshRow m u:=by
  by_cases h:x.val<m
  · exact Or.inl ⟨⟨x.val,h⟩,Fin.ext rfl⟩
  · exact Or.inr ⟨⟨x.val-m,by have:=x.isLt;omega⟩,Fin.ext (by change x.val=m+(x.val-m);omega)⟩

private theorem covered (T:ExactTable n m) (q:ℕ):Function.Surjective (embed T q):=by
  rintro ⟨⟨⟨c,j⟩,⟨d,k⟩⟩,h⟩
  rcases row_cases c with ⟨c,rfl⟩|⟨u,rfl⟩ <;>rcases row_cases d with ⟨d,rfl⟩|⟨v,rfl⟩
  · exact ⟨.inl ⟨((c,j),(d,k)),(original T q (c,j) (d,k)).mp h⟩,rfl⟩
  · obtain ⟨_,owners⟩:=h
    change (pad T q).owner (oldRow q c) j≤(pad T q).owner (freshRow m v) k at owners
    rw [old_owner,fresh_owner] at owners
    change 2*q+(T.owner c j).val≤2*(q-1-v.val)+(decide (k.val=0)).toNat at owners
    have:=v.isLt
    by_cases b:k.val=0 <;>simp only [b,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] at owners <;>omega
  · have ord:=h.1
    change 3*(m+u.val)+j.val<3*d.val+k.val at ord
    have:=d.isLt;have:=k.isLt;omega
  · obtain ⟨ord,owners⟩:=h
    change 3*(m+u.val)+j.val<3*(m+v.val)+k.val at ord
    change (pad T q).owner (freshRow m u) j≤(pad T q).owner (freshRow m v) k at owners
    rw [fresh_owner,fresh_owner] at owners
    change 2*(q-1-u.val)+(decide (j.val=0)).toNat≤2*(q-1-v.val)+(decide (k.val=0)).toNat at owners
    have hu:=u.isLt;have hv:=v.isLt;have hj:=j.isLt;have hk:=k.isLt
    have names:u=v ∧ j=1 ∧ k=2:=by
      by_cases a:j.val=0 <;>by_cases b:k.val=0 <;>simp only [a,b,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] at owners <;>
        refine ⟨Fin.ext (by omega),Fin.ext (by change j.val=1;omega),Fin.ext (by change k.val=2;omega)⟩
    rcases names with ⟨rfl,rfl,rfl⟩
    exact ⟨.inr u,rfl⟩

private theorem one_to_one (T:ExactTable n m) (q:ℕ):Function.Injective (embed T q):=by
  rintro (a|u) (b|v) e
  · have pair:=congrArg Subtype.val e
    apply congrArg Sum.inl;apply Subtype.ext;apply Prod.ext <;>apply Prod.ext
    · exact Fin.ext (congrArg (fun x:Position (m+q)×Position (m+q)=>x.1.1.val) pair)
    · exact congrArg (fun x:Position (m+q)×Position (m+q)=>x.1.2) pair
    · exact Fin.ext (congrArg (fun x:Position (m+q)×Position (m+q)=>x.2.1.val) pair)
    · exact congrArg (fun x:Position (m+q)×Position (m+q)=>x.2.2) pair
  · have h:=congrArg (fun x:Crossed (pad T q)=>x.val.1.1.val) e
    change a.val.1.1.val=m+v.val at h;have:=a.val.1.1.isLt;omega
  · have h:=congrArg (fun x:Crossed (pad T q)=>x.val.1.1.val) e
    change m+u.val=b.val.1.1.val at h;have:=b.val.1.1.isLt;omega
  · have h:=congrArg (fun x:Crossed (pad T q)=>x.val.1.1.val) e
    change m+u.val=m+v.val at h;exact congrArg Sum.inr (Fin.ext (by omega))

def crossings (T:ExactTable n m) (q:ℕ):Crossed T⊕Fin q≃Crossed (pad T q):=Equiv.ofBijective _ ⟨one_to_one T q,covered T q⟩
theorem count_crossings (T:ExactTable n m) (q:ℕ):Nat.card (Crossed (pad T q))=Nat.card (Crossed T)+q:=by
  rw [Nat.card_congr (crossings T q).symm,Nat.card_sum,Nat.card_fin]
#print axioms count_crossings
end Paper7.OrdinaryMenuDiagonal.RegularRows
