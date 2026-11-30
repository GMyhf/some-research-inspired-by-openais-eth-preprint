import Paper7.DegreeThreePlaneOuterPrimitives
import Paper7.DegreeThreePlaneOuterCompose
import Paper7.DegreeThreePlaneOuterGroups

/-! The fixed variable spine is routed down the entire consecutive block of
occurrences. Only internal names of that block are suppressed. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed
open Mesh Mesh.Outer
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m)
abbrev Reach (a b:Name T):Prop:=Nonempty (Corridor.Path (Adj T) (temp T) a b)
theorem edge (e:Primitive T):Reach T e.src e.dst:=⟨Corridor.Path.one ⟨e,rfl,rfl⟩⟩
theorem join {a b c:Name T} (x:Reach T a b) (y:Reach T b c) (tmp:temp T b):Reach T a c:=by
  obtain ⟨P⟩:=x;obtain ⟨Q⟩:=y;exact ⟨P.append Q tmp⟩
abbrev Index:=Fin (3*m)
def front (i:Index (m:=m)):Name T:=.left (.cell i 0)
def back (i:Index (m:=m)):Name T:=.left (.cell i 1)
def seam (i:Fin (3*m+1)):Name T:=.left (.join i false)
theorem head_ (i:Index (m:=m)):Reach T (seam T i.rev.succ) (front T i):=edge T (.var i 0)
theorem core (i:Index (m:=m)):Reach T (front T i) (back T i):=edge T (.var i 1)
theorem foot (i:Index (m:=m)):Reach T (back T i) (seam T i.rev.castSucc):=edge T (.var i 2)
theorem adjacent {i j:Index (m:=m)} (next:i.val+1=j.val):Reach T (back T i) (front T j):=by
  have same:i.rev.castSucc=j.rev.succ:=by
    apply Fin.ext;change 3*m-(i.val+1)=3*m-(j.val+1)+1
    have hj:=j.isLt;omega
  have h:=foot T i;rw [same] at h
  exact join T h (head_ T j) trivial
theorem spine {i j:Index (m:=m)} (le:i≤j) (same:owner T i=owner T j):Reach T (front T i) (back T j):=by
  have aux (d:ℕ) (v:Index (m:=m)) (len:i.val+d=v.val) (eq:owner T i=owner T v):Reach T (front T i) (back T v):=by
    induction d generalizing v with
    | zero=>have h:i=v:=Fin.ext (by omega);rw [h];exact core T v
    | succ d ih=>
      let u:Index (m:=m):=⟨i.val+d,by have:=v.isLt;omega⟩
      have next:u.val+1=v.val:=len
      have lo:i≤u:=Nat.le_add_right i.val d
      have hi:u<v:=by change u.val<v.val;omega
      have eu:owner T i=owner T u:=le_antisymm (monotone_ T lo) (show owner T u≤owner T i from (owner_order T hi).trans_eq (congrArg Fin.val eq).symm)
      have old:=ih u rfl eu
      have ft:temp T (front T v):=by change ¬first T v;exact fun h=>h u hi (eu.symm.trans eq)
      have bt:temp T (back T u):=by change ¬last_ T u;exact fun h=>h v hi (eu.symm.trans eq)
      exact join T (join T old (adjacent T next) bt) (core T v) ft
  exact aux (j.val-i.val) j (Nat.add_sub_of_le le) same
theorem block (live:T.Live) (v:Fin n):Reach T (front T (top T live v)) (back T (bottom T live v)):=by
  apply spine T
  · apply top_le T live (bottom_owner T live v)
  · rw [top_owner,bottom_owner]
theorem between_blocks (live:T.Live) {v w:Fin n} (more:v.val+1=w.val):
    Reach T (back T (bottom T live v)) (front T (top T live w)):=adjacent T (blocks_adjacent T live more)
theorem first_block (live:T.Live) (v:Fin n) (v0:v.val=0): (top T live v).val=0:=by
  let i:Index (m:=m):=⟨0,Nat.zero_lt_of_lt (top T live v).isLt⟩
  have l:owner T i≤v:=(monotone_ T (show i≤top T live v from Nat.zero_le _)).trans_eq (top_owner T live v)
  have val:owner T i=v:=Fin.ext (by change (owner T i).val≤v.val at l;omega)
  exact Nat.eq_zero_of_le_zero (top_le T live val)
theorem final_block (live:T.Live) (v:Fin n) (lastv:v.val+1=n): (bottom T live v).val+1=3*m:=by
  let i:Index (m:=m):=⟨3*m-1,by have:=(bottom T live v).isLt;omega⟩
  have e:bottom T live v ≤ i :=by change (bottom T live v).val≤3*m-1;have:=(bottom T live v).isLt;omega
  have l:v≤owner T i:=by simpa only [bottom_owner] using monotone_ T e
  have own:owner T i=v:=Fin.ext (by change v.val≤(owner T i).val at l;have:=(owner T i).isLt;omega)
  have eq:i=bottom T live v:=le_antisymm (le_bottom T live own) e
  have v_:=congrArg Fin.val eq;change 3*m-1=(bottom T live v).val at v_
  have:=(bottom T live v).isLt;omega
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed.block
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Fixed.final_block

