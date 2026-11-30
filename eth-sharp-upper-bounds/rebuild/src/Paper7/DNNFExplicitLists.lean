import Paper7.DNNFExplicitGraph
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma

/-! A public executable enumeration. Loops are deleted before the ordinary
CNF is printed, while repeated oriented edges remain charged as occurrences. -/
namespace Paper7.DNNF.Explicit

def vertices (N : ℕ) : List (Square N) :=
  ((List.finRange N).product (List.finRange N)).map
    (fun p=>((p.1.val:ZMod N),(p.2.val:ZMod N)))

theorem vertices_length (N : ℕ) : (vertices N).length=N*N := by
  rw [vertices,List.length_map]
  calc
    _=(List.finRange N).length*(List.finRange N).length:=List.length_product _ _
    _=N*N:=by simp

theorem vertices_complete (N : ℕ) [NeZero N] (v : Square N) : v∈vertices N := by
  apply List.mem_map.mpr
  refine ⟨(⟨v.1.val,ZMod.val_lt v.1⟩,⟨v.2.val,ZMod.val_lt v.2⟩),?_,?_⟩
  · simp
  · simp

def tags : List Generator :=
  (List.finRange 4).flatMap (fun j=>[.inl (j,false),.inl (j,true)]) ++
    [.inr false,.inr true]

theorem tags_length : tags.length=10 := rfl

theorem tags_complete (j : Generator) : j∈tags := by
  rcases j with ⟨j,b⟩|b <;> cases b <;> simp [tags]

def edgeList (N : ℕ) : List (Square N×Square N) :=
  (vertices N).flatMap fun v=>
    (tags.filter (fun j=>generator N j v≠v)).map (fun j=>(v,generator N j v))

theorem edgeList_length (N : ℕ) : (edgeList N).length≤10*(N*N) := by
  have bound (l : List (Square N)) :
      (l.flatMap fun v=>(tags.filter (fun j=>generator N j v≠v)).map
        (fun j=>(v,generator N j v))).length≤10*l.length:=by
    induction l with
    | nil=>simp
    | cons v l ih=>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      have h:=List.length_filter_le (fun j=>decide (generator N j v≠v)) tags
      rw [tags_length] at h
      omega
  simpa only [edgeList,vertices_length] using bound (vertices N)

theorem edgeList_mem (N : ℕ) [NeZero N] (a b : Square N) :
    (a,b)∈edgeList N↔b≠a ∧ ∃j : Generator,b=generator N j a := by
  constructor
  · intro h
    obtain ⟨v,_,h⟩:=List.mem_flatMap.mp h
    obtain ⟨j,h,eq⟩:=List.mem_map.mp h
    have eqv:=congrArg Prod.fst eq
    have eqb:=congrArg Prod.snd eq
    change v=a at eqv
    change generator N j v=b at eqb
    subst v
    refine ⟨?_,j,eqb.symm⟩
    have ne:generator N j a≠a:=by simpa using (List.mem_filter.mp h).2
    exact eqb ▸ ne
  · rintro ⟨ne,j,rfl⟩
    exact List.mem_flatMap.mpr ⟨a,vertices_complete N a,
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨tags_complete j,by simpa using ne⟩,rfl⟩⟩

theorem edgeList_pos (N : ℕ) [NeZero N] (x : Square N→Bool) :
    (∀e∈edgeList N,x e.1=true∨x e.2=true)↔(graph N).pos x := by
  constructor
  · intro h a b edge
    obtain ⟨ne,j,eq|eq⟩:=(graph_index N a b).mp edge
    · exact h (a,b) ((edgeList_mem N a b).mpr ⟨ne,j,eq⟩)
    · have reverse:a=generator N j b:=by simp [eq]
      exact (h (b,a) ((edgeList_mem N b a).mpr ⟨ne.symm,j,reverse⟩)).symm
  · intro h e mem
    obtain ⟨ne,j,eq⟩:=(edgeList_mem N e.1 e.2).mp mem
    exact h e.1 e.2 ((graph_index N e.1 e.2).mpr ⟨ne,j,Or.inl eq⟩)

#print axioms edgeList_mem
#print axioms edgeList_pos
end Paper7.DNNF.Explicit
