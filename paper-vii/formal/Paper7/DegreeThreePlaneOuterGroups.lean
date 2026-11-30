import Paper7.DegreeThreePlaneOuterSkeleton

/-! Every live variable occupies one nonempty, consecutive block of
the actual insertion order. The two ends of the block are the original
variable vertices on the exterior spine. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m) (live:T.Live)

def occurrences:Fin (3*m)≃Fin m×Fin 3:=(addresses T).trans ((finCongr (Nat.mul_comm 3 m)).trans finProdFinEquiv.symm)
theorem occurrence_at (i:Fin (3*m)):occurrences T i=occurrence T i:=rfl

include live in
theorem owner_onto:Function.Surjective (owner T):=by
  intro v;obtain ⟨c,j,eq⟩:=live v
  obtain ⟨i,hit⟩:=(occurrences T).surjective (c,j)
  change occurrence T i=(c,j) at hit
  exact ⟨i,by unfold owner;rw [hit];exact eq⟩

def group (v:Fin n):Finset (Fin (3*m)):=Finset.univ.filter (fun i=>owner T i=v)
theorem mem_group (v:Fin n) (i:Fin (3*m)):i∈group T v↔owner T i=v:=by simp [group]
include live in
theorem group_live (v:Fin n):(group T v).Nonempty:=by obtain ⟨i,h⟩:=owner_onto T live v;exact ⟨i,(mem_group T v i).mpr h⟩

def top (v:Fin n):Fin (3*m):=(group T v).min' (group_live T live v)
def bottom (v:Fin n):Fin (3*m):=(group T v).max' (group_live T live v)
@[simp] theorem top_owner (v:Fin n):owner T (top T live v)=v:=(mem_group T v _).mp (Finset.min'_mem _ _)
@[simp] theorem bottom_owner (v:Fin n):owner T (bottom T live v)=v:=(mem_group T v _).mp (Finset.max'_mem _ _)
theorem top_le {v:Fin n} {i:Fin (3*m)} (eq:owner T i=v):top T live v ≤ i:=Finset.min'_le _ _ ((mem_group T v i).mpr eq)
theorem le_bottom {v:Fin n} {i:Fin (3*m)} (eq:owner T i=v):i≤bottom T live v:=Finset.le_max' _ _ ((mem_group T v i).mpr eq)

theorem starts (i:Fin (3*m)):first T i↔top T live (owner T i)=i:=by
  constructor
  · intro h;apply le_antisymm (top_le T live rfl);by_contra! e
    exact h _ e (top_owner T live _)
  · intro eq j lt_ same;have lo:=top_le T live same;rw [eq] at lo;exact (not_lt.mpr lo) lt_

theorem ends (i:Fin (3*m)):last_ T i↔bottom T live (owner T i)=i:=by
  constructor
  · intro h;apply le_antisymm _ (le_bottom T live rfl);by_contra! e
    exact h _ e (bottom_owner T live _).symm
  · intro eq j lt_ same;have hi:=le_bottom T live same.symm;rw [eq] at hi;exact (not_lt.mpr hi) lt_

theorem monotone_ {i j:Fin (3*m)} (h:i≤j):owner T i≤owner T j:=by
  rcases h.lt_or_eq with lt_|rfl
  · exact owner_order T lt_
  · rfl

theorem ordered {v w:Fin n} (less:v<w):bottom T live v<top T live w:=by
  by_contra! h
  have g:=monotone_ T h;simp only [top_owner,bottom_owner] at g;exact (not_lt.mpr g) less

theorem blocks_adjacent {v w:Fin n} (next:v.val+1=w.val):
    (bottom T live v).val+1=(top T live w).val:=by
  have lt_:=ordered T live (show v<w by change v.val<w.val;omega)
  let j:Fin (3*m):=⟨(bottom T live v).val+1,by have:=(top T live w).isLt;change (bottom T live v).val<(top T live w).val at lt_;omega⟩
  have a:bottom T live v<j:=by change (bottom T live v).val<(bottom T live v).val+1;omega
  have b:j≤top T live w:=by exact lt_
  have lo:=monotone_ T a.le;have hi:=monotone_ T b
  simp only [bottom_owner,top_owner] at lo hi
  have vw:owner T j=v ∨ owner T j=w:=by
    have l:v.val≤(owner T j).val:=lo;have h:(owner T j).val≤w.val:=hi
    rcases (show (owner T j).val=v.val ∨ (owner T j).val=w.val by omega) with u|u
    · exact .inl (Fin.ext u)
    · exact .inr (Fin.ext u)
  rcases vw with same|same
  · exact False.elim ((not_lt.mpr (le_bottom T live same)) a)
  · exact congrArg Fin.val (le_antisymm b (top_le T live same))
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.blocks_adjacent
