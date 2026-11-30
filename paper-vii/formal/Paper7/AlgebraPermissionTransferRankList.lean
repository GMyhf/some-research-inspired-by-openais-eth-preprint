import Paper7.AlgebraPermissionTransferTables

/-! The original filtered public grid has an explicit triangular
enumeration. Passing to natural indices preserves its precise order. -/
namespace Paper7.PermissionTransferRankList
open PermissionTransferIndices PermissionTransferRank
abbrev Axes:=ℕ×ℕ×ℕ
def natural {h:ℕ} (s:Sample h):Axes:=(s.1.val,s.2.1.val,s.2.2.val)
def full (h:ℕ):List Axes:=(List.range (h+1)).flatMap fun i=>(List.range (h+1)).flatMap fun j=>
  (List.range (h+1)).map (fun k=>(i,j,k))
def line (h i j:ℕ):List Axes:=(List.range (h-i-j+1)).map fun k=>(i,j,k)
def slab (h i:ℕ):List Axes:=(List.range (h-i+1)).flatMap fun j=>line h i j
def tri (h:ℕ):List Axes:=(List.range (h+1)).flatMap (slab h)

theorem finvals (n:ℕ):(List.finRange n).map Fin.val=List.range n:=by
  apply List.ext_getElem
  · simp
  · intro i _ _;simp

theorem grid_map (h:ℕ):(grid h).map natural=full h:=by
  rw [full,←finvals (h+1)]
  simp only [grid,List.product,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,natural]

theorem original (h:ℕ):(list h).map natural=(full h).filter fun s=>decide (s.1+s.2.1+s.2.2≤h):=by
  rw [←grid_map,List.filter_map]
  rfl

theorem trim {α:Type} (n s:ℕ) (hs:s≤n) (f:ℕ→List α) (hz:∀ i : ℕ, (s ≤ i) → (i<n) → f i=[]):
    (List.range n).flatMap f=(List.range s).flatMap f:=by
  obtain ⟨b,eq⟩:=Nat.exists_eq_add_of_le hs
  rw [eq,List.range_add,List.flatMap_append]
  have zero:((List.range b).map (s+·)).flatMap f=[]:=by
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hi
    apply hz _ (Nat.le_add_right ..);have:=List.mem_range.mp hj;omega
  rw [zero,List.append_nil]

theorem take_range (n s:ℕ) (hs:s≤n): (List.range n).filter (fun k=>decide (k<s))=List.range s:=by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hs
  rw [List.range_add,List.filter_append]
  have pre:(List.range s).filter (fun k=>decide (k<s))=List.range s:=by
    apply List.filter_eq_self.mpr;intro k hk;simpa using List.mem_range.mp hk
  have aft:((List.range b).map (s+·)).filter (fun k=>decide (k<s))=[]:=by
    apply List.filter_eq_nil_iff.mpr;intro k hk
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hk;simp
  rw [pre,aft,List.append_nil]

def valid (h:ℕ) (s:Axes):Bool:=decide (s.1+s.2.1+s.2.2≤h)
theorem inside (h i j:ℕ):((List.range (h+1)).map (fun k=>(i,j,k))).filter (valid h)=
    if i+j≤h then line h i j else []:=by
  rw [List.filter_map]
  by_cases ij:i+j≤h
  · rw [if_pos ij]
    have eq:valid h ∘ (fun k=>(i,j,k)) = (fun k=>decide (k<h-i-j+1)):=by
      funext k;by_cases c:k<h-i-j+1 <;> simp (disch:=omega) [valid,c] <;> omega
    rw [eq,take_range (h+1) _ (by omega)];rfl
  · rw [if_neg ij]
    have z:(List.range (h+1)).filter (valid h ∘ (fun k=>(i,j,k)))=[]:=by
      apply List.filter_eq_nil_iff.mpr;intro k _;simp [valid];omega
    rw [z,List.map_nil]

theorem triangular (h:ℕ):(list h).map natural=tri h:=by
  rw [original]
  change (full h).filter (valid h)=tri h
  rw [full,tri,List.filter_flatMap]
  apply List.flatMap_congr;intro i hi
  have ok:i≤h:=by have:=List.mem_range.mp hi;omega
  rw [List.filter_flatMap]
  simp_rw [inside]
  rw [trim (h+1) (h-i+1) (by omega) _ (by intro j hj _;exact if_neg (by omega))]
  apply List.flatMap_congr;intro j hj
  have:=List.mem_range.mp hj;exact if_pos (by omega)

#print axioms grid_map
#print axioms triangular
end Paper7.PermissionTransferRankList
