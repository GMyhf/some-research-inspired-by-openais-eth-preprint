import Paper7.NormalBarrierSparseWalshCITapeRankNumbers

/-! The binary block/magnitude/bin ordering gives each seed the
stable ordering obtained by sorting its original bin enumeration. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RankLayout
open NativeDfsControl.Files RankNumbers

abbrev Cell (q n:ℕ):=Fin q×Fin n
def row (weight:Cell q n→ℕ) (a:Fin q):=Largest.sorted (fun i=>weight (a,i)) (List.finRange n)
def sequence (weight:Cell q n→ℕ):=(List.finRange q).flatMap (fun a=>(row weight a).map (Prod.mk a))
def number (M B:ℕ) (weight:Cell q n→ℕ) (a:Cell q n):=a.1.val*(M*B)+rankVal (M-1) B (weight a) a.2.val
theorem inner {M B:ℕ} (live:0<M) (room:n≤B) (weight:Cell q n→ℕ) (a:Cell q n):
    rankVal (M-1) B (weight a) a.2.val<M*B := by
  have hi:M-1-weight a<M:=by omega
  simpa only [rankVal,Nat.add_zero] using block_lt (j:=0) hi (a.2.isLt.trans_le room)
theorem lex {M B:ℕ} (live:0<M) (room:n≤B) (weight:Cell q n→ℕ) (bounded:∀i,weight i<M) (a b:Cell q n):
    number M B weight a≤number M B weight b ↔ a.1.val<b.1.val ∨ (a.1=b.1 ∧
      (weight b<weight a ∨ (weight b=weight a ∧ a.2.val≤b.2.val))) := by
  have ac:weight a≤M-1:=by have h:=bounded a;omega
  have bc:weight b≤M-1:=by have h:=bounded b;omega
  simp only [number,block_le (inner live room weight a) (inner live room weight b),
    numerical ac bc (a.2.isLt.trans_le room) (b.2.isLt.trans_le room),Fin.val_inj]
theorem on (weight:Cell q n→ℕ) (a:Cell q n):a∈sequence weight:=by
  apply List.mem_flatMap.mpr
  exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,(Largest.perm _ _).mem_iff.mpr (List.mem_finRange _),rfl⟩⟩
theorem distinct (weight:Cell q n→ℕ):(sequence weight).Nodup := by
  rw [sequence,List.nodup_flatMap]
  refine ⟨fun a _=>((Largest.perm _ _).nodup_iff.mpr (List.nodup_finRange _)).map (fun _ _ h=>congrArg Prod.snd h),?_⟩
  apply (List.pairwise_lt_finRange q).imp
  intro a b h;apply List.disjoint_left.mpr;intro i ia ib
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp ia;obtain ⟨_,_,eq_⟩:=List.mem_map.mp ib
  exact (Fin.ne_of_lt h) (congrArg Prod.fst eq_).symm
theorem ordered {M B:ℕ} (live:0<M) (room:n≤B) (weight:Cell q n→ℕ) (bounded:∀i,weight i<M):
    (sequence weight).Pairwise (fun a b=>number M B weight a≤number M B weight b) := by
  rw [sequence,List.pairwise_flatMap];constructor
  · intro s _;rw [List.pairwise_map]
    have cap (i:Fin n):weight (s,i)≤M-1:=by have h:=bounded (s,i);omega
    apply (RankNumbers.original_order (fun i=>weight (s,i)) (M-1) B cap room).imp
    intro i j h;exact Nat.add_le_add_left h _
  · apply (List.pairwise_lt_finRange q).imp
    intro s j h a ha b hb;obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha;obtain ⟨z,_,rfl⟩:=List.mem_map.mp hb
    exact (lex live room weight bounded _ _).2 (Or.inl h)

theorem exact_ {M B k:ℕ} (live:0<M) (room:n≤B) (w:Cell q n→ℕ) (bounded:∀i,w i<M)
    (f:Cell q n→Word) (agrees:∀a,TypedSort.value k (f a)=number M B w a) (xs:List (Cell q n))
    (unique:xs.Nodup) (full:∀a,a∈xs):TypedSort.order f xs k=sequence w := by
  let rel:=fun a b:Cell q n=>number M B w a≤number M B w b
  letI:IsAntisymm _ rel:=⟨by
    intro a b ab ba
    obtain ha:= (lex live room w bounded a b).1 ab
    obtain hb:= (lex live room w bounded b a).1 ba
    have first:a.1=b.1:=Fin.ext (by omega)
    have second:a.2=b.2:=Fin.ext (by omega)
    exact Prod.ext first second⟩
  apply List.eq_of_perm_of_sorted (r:=rel)
  · apply (TypedSort.perm f xs k).trans
    exact (List.perm_ext_iff_of_nodup unique (distinct w)).2 (fun a=>⟨fun _=>on w a,fun _=>full a⟩)
  · apply (TypedSort.increasing f xs k).imp
    intro a b h;change number M B w a≤number M B w b;simpa only [agrees] using h
  · exact ordered live room w bounded

end Paper7.NormalBarrier.SparseWalshCI.RankLayout
#print axioms Paper7.NormalBarrier.SparseWalshCI.RankLayout.exact_

