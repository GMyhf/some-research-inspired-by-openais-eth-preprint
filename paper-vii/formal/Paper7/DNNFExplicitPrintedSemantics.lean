import Paper7.DNNFExplicitPrintedEdges
import Paper7.DNNFExplicitCNF

namespace Paper7.DNNF.Explicit.Printed

def stepEdges (N : ℕ) (v : Square N) : List (Square N×Square N) :=
  tags.flatMap fun j=>if fourGenerator N j v=v then [] else [(v,fourGenerator N j v)]

theorem action_loops (N : ℕ) [NeZero N] (x y : ℕ) (hx : x<N) (hy : y<N) :
    (fourGenerator N (.inr true) (vertex N (x,y))=vertex N (x,y) ↔ N-1=0) ∧
    (fourGenerator N (.inr false) (vertex N (x,y))=vertex N (x,y) ↔ N-1=0) ∧
    (fourGenerator N (.inl true) (vertex N (x,y))=vertex N (x,y) ↔ y=0) ∧
    (fourGenerator N (.inl false) (vertex N (x,y))=vertex N (x,y) ↔ x=0) := by
  have pos:0<N:=NeZero.pos N
  obtain ⟨a,b,c,d⟩:=point_actions N x y
  rw [←a,←b,←c,←d]
  rw [vertex_eq N _ _ ⟨Nat.mod_lt _ pos,hy⟩ ⟨hx,hy⟩,
    vertex_eq N _ _ ⟨hx,Nat.mod_lt _ pos⟩ ⟨hx,hy⟩,
    vertex_eq N _ _ ⟨Nat.mod_lt _ pos,hy⟩ ⟨hx,hy⟩,
    vertex_eq N _ _ ⟨hx,Nat.mod_lt _ pos⟩ ⟨hx,hy⟩]
  simp only [Prod.mk.injEq,and_true,true_and]
  rw [shift_loop N x hx,shift_loop N y hy,shear_loop N x y hx hy,
    show (x+y)%N=y↔x=0 by simpa only [Nat.add_comm] using shear_loop N y x hy hx]
  omega

theorem point_mapped (N : ℕ) [NeZero N] (x y : ℕ) (hx : x<N) (hy : y<N) :
    (atPoint N x y).map (edge N)=stepEdges N (vertex N (x,y)) := by
  obtain ⟨la,lb,lc,ld⟩:=action_loops N x y hx hy
  obtain ⟨a,b,c,d⟩:=point_actions N x y
  simp only [stepEdges,tags,List.flatMap_cons,List.flatMap_nil,List.append_nil,la,lb,lc,ld]
  unfold atPoint
  split_ifs <;> simp [edge,a,b,c,d]

theorem stepEdges_mem (N : ℕ) (v u w : Square N) :
    (u,w)∈stepEdges N v↔u=v ∧ w≠v ∧ ∃j,w=fourGenerator N j v := by
  constructor
  · intro h
    obtain ⟨j,_,h⟩:=List.mem_flatMap.mp h
    split_ifs at h with eq
    · simp at h
    · have pair:=List.mem_singleton.mp h
      have left:u=v:=congrArg Prod.fst pair
      have right:w=fourGenerator N j v:=congrArg Prod.snd pair
      exact ⟨left,by simpa only [right] using eq,⟨j,right⟩⟩
  · rintro ⟨rfl,ne,j,rfl⟩
    apply List.mem_flatMap.mpr
    exact ⟨j,tags_complete j,by simp only [ne,↓reduceIte,List.mem_singleton]⟩

theorem entries_mem (N : ℕ) [NeZero N] (v u : Square N) :
    (v,u)∈(entries N).map (edge N)↔u≠v ∧ ∃j,u=fourGenerator N j v := by
  simp only [entries,List.map_flatMap,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    rw [point_mapped N x y hx hy,stepEdges_mem] at h
    obtain ⟨rfl,ne,labels⟩:=h
    exact ⟨ne,labels⟩
  · intro h
    have hx:=v.1.val_lt
    have hy:=v.2.val_lt
    have eq:vertex N (v.1.val,v.2.val)=v:=by simp [vertex]
    refine ⟨v.1.val,hx,v.2.val,hy,?_⟩
    rw [point_mapped N _ _ hx hy,eq,stepEdges_mem]
    exact ⟨rfl,h⟩

theorem entries_pos (N : ℕ) [NeZero N] (x : Square N→Bool) :
    (∀e∈(entries N).map (edge N),x e.1=true ∨ x e.2=true)↔(graph N).pos x := by
  constructor
  · intro h v u adj
    obtain ⟨ne,j,forward|reverse⟩:=(four_index N v u).mp adj
    · exact h (v,u) ((entries_mem N v u).mpr ⟨ne,j,forward⟩)
    · have forward:v=fourGenerator N j u:=by rw [reverse];simp
      have a:=h (u,v) ((entries_mem N u v).mpr ⟨Ne.symm ne,j,forward⟩)
      exact a.symm
  · intro h e he
    obtain ⟨ne,j,forward⟩:=(entries_mem N e.1 e.2).mp he
    exact h e.1 e.2 ((four_index N e.1 e.2).mpr ⟨ne,j,Or.inl forward⟩)

#print axioms point_mapped
#print axioms entries_pos
end Paper7.DNNF.Explicit.Printed
