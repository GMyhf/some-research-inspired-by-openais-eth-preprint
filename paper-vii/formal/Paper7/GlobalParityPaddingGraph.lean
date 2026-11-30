import Paper7.GlobalParitySubdivideTour
import Paper7.GlobalParityPrintedPadding

/-! The extra numerical vertices occupy the final contiguous range.
Every arc originally entering zero instead enters the first extra vertex.
The extra tail is the unique directed path back to zero. -/
namespace Paper7.GlobalParityPaddingGraph
open Equiv GlobalParitySubdivideTour
def bit (d k:ℕ) (G:ℕ→ℕ→Bool) (i j:ℕ):Bool:=
  if i<d then
    if j=0 then decide (k=0) && G i 0
    else if j<d then G i j else decide (j=d) && G i 0
  else decide ((j=i+1 ∧ i+1<d+k) ∨ (j=0 ∧ i+1=d+k))
def matrix (d k:ℕ) (G:ℕ→ℕ→Bool) (i j:Fin (d+k)):=bit d k G i.val j.val
theorem initial (G:ℕ→ℕ→Bool) (i j:Fin d):matrix d 0 G i j=G i.val j.val:=by
  change bit d 0 G i.val j.val=_
  by_cases z:j.val=0 <;> simp [bit,i.isLt,j.isLt,z]
theorem old_old (G:ℕ→ℕ→Bool) (i j:Fin (d+k)):
    bit d (k+1) G i.val j.val=(decide (j.val≠0) && bit d k G i.val j.val):=by
  by_cases x:i.val<d
  · by_cases y:j.val=0 <;>simp [bit,x,y]
  · have ij:=i.isLt;have jj:=j.isLt
    by_cases y:j.val=0
    · simp [bit,x,y];omega
    · simp only [bit,if_neg x,decide_eq_true y,Bool.true_and,decide_eq_decide];omega
theorem old_new (G:ℕ→ℕ→Bool) (positive:0<d) (i:Fin (d+k)):
    bit d (k+1) G i.val (d+k)=bit d k G i.val 0:=by
  have hi:¬ d+k<d:=by omega
  by_cases x:i.val<d
  · by_cases step:k=0 <;> simp [bit,x,hi,step,positive.ne']
  · simp only [bit,if_neg x]
    apply decide_eq_decide.mpr
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact Or.inr ⟨by trivial,h.symm⟩
      · omega
    · rintro (⟨impossible,_⟩|⟨_,h⟩)
      · omega
      · exact Or.inl ⟨h.symm,by omega⟩
theorem new_old (G:ℕ→ℕ→Bool) (j:Fin (d+k)):
    bit d (k+1) G (d+k) j.val=decide (j.val=0):=by
  have h:¬d+k<d:=by omega
  simp only [bit,if_neg h];apply decide_eq_decide.mpr;omega
theorem new_new (G:ℕ→ℕ→Bool) (positive:0<d):
    bit d (k+1) G (d+k) (d+k)=false:=by
  have h:¬d+k<d:=by omega
  simp only [bit,if_neg h];apply decide_eq_false;omega
def label (d k:ℕ):Fin (d+(k+1))≃Option (Fin (d+k)):=finSuccEquiv' (Fin.last (d+k))
theorem label_new (d k:ℕ):label d k (Fin.last (d+k))=none:=finSuccEquiv'_at _
theorem label_old (d k:ℕ) (i:Fin (d+k)):label d k i.castSucc=some i:=finSuccEquiv'_last_apply_castSucc i
theorem one (G:ℕ→ℕ→Bool) (positive:0<d) (i j:Fin (d+(k+1))):
    matrix d (k+1) G i j=graph (matrix d k G) (⟨0,by omega⟩:Fin (d+k)) (label d k i) (label d k j):=by
  let a:Fin (d+k):=⟨0,by omega⟩
  have parts (z:Fin (d+(k+1))):z=Fin.last (d+k) ∨ ∃u:Fin (d+k),z=u.castSucc:=
    Fin.lastCases (Or.inl rfl) (fun u=>Or.inr ⟨u,rfl⟩) z
  rcases parts i with rfl|⟨i,rfl⟩ <;>rcases parts j with rfl|⟨j,rfl⟩
  · rw [label_new];exact new_new G positive
  · rw [label_new,label_old];exact (new_old G j).trans (by rw [graph];exact decide_eq_decide.mpr ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩)
  · rw [label_new,label_old];exact old_new G positive i
  · rw [label_old,label_old];exact (old_old G i j).trans (by simp only [graph,ne_eq,Fin.ext_iff];rfl)
#print axioms one
end Paper7.GlobalParityPaddingGraph
