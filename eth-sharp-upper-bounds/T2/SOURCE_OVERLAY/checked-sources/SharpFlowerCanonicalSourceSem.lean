import SharpFlowerCanonicalSourceRow

set_option autoImplicit false
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalSource
open Paper7 Paper7.MainSparse

theorem even_code_fit {n : ℕ} (i : Fin n) : (evenLit i).val<2*n := (evenLit i).isLt
theorem odd_code_fit {n : ℕ} (i : Fin n) : (oddLit i).val<2*n := (oddLit i).isLt

theorem codes_fit (x : UnitsRequest) (z : ℕ) (h : z∈codes x) : z<2*x.vars := by
  obtain ⟨v,_,mem⟩:=List.mem_flatMap.mp h
  rcases List.mem_append.mp mem with ln|lp
  · by_cases a : oddLit v∈x.H
    · have b : z=(evenLit v).val := by simpa only [if_pos a,List.mem_singleton] using ln
      rw [b]
      exact even_code_fit v
    · simp only [if_neg a,List.not_mem_nil] at ln
  · by_cases a : evenLit v∈x.H
    · have b : z=(oddLit v).val := by simpa only [if_pos a,List.mem_singleton] using lp
      rw [b]
      exact odd_code_fit v
    · simp only [if_neg a,List.not_mem_nil] at lp

private theorem card_flat {α β : Type} (f : α→List β) (a : ∀ v,(f v).length≤2)
    (xs : List α) : (xs.flatMap f).length≤2*xs.length := by
  induction xs with
  | nil=>rfl
  | cons u vs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have g:=a u
    omega

theorem codes_len (x : UnitsRequest) : (codes x).length≤2*x.vars := by
  unfold codes
  have a := card_flat (fun i : Fin x.vars=>
    (if oddLit i∈x.H then [(evenLit i).val] else [])++
    (if evenLit i∈x.H then [(oddLit i).val] else []))
    (fun i=>by
      by_cases a:oddLit i∈x.H <;> by_cases b:evenLit i∈x.H <;> simp [a,b])
    (List.finRange x.vars)
  simpa using a

/-- Exact polarity transport for every emitted canonical literal lane. -/
theorem code_member (x : UnitsRequest) (j : Fin (2*x.vars)) :
    j.val∈codes x ↔ Polarity.swap x.vars j∈x.H := by
  constructor
  · intro h
    obtain ⟨v,_,mem⟩:=List.mem_flatMap.mp h
    rcases List.mem_append.mp mem with ln|lp
    · by_cases a : oddLit v∈x.H
      · have eq : j=evenLit v := Fin.ext (by simpa only [if_pos a,List.mem_singleton] using ln)
        rw [eq,Polarity.swap_even]
        exact a
      · simp only [if_neg a,List.not_mem_nil] at ln
    · by_cases a : evenLit v∈x.H
      · have eq : j=oddLit v := Fin.ext (by simpa only [if_pos a,List.mem_singleton] using lp)
        rw [eq,Polarity.swap_odd]
        exact a
      · simp only [if_neg a,List.not_mem_nil] at lp
  · intro h
    have jb := j.isLt
    let v : Fin x.vars:=⟨j.val/2,by omega⟩
    apply List.mem_flatMap.mpr
    refine ⟨v,by simp,?_⟩
    by_cases parity : j.val%2=0
    · have eq : j=evenLit v := Fin.ext (by change j.val=j.val/2+j.val/2;omega)
      rw [eq,Polarity.swap_even] at h
      rw [eq]
      exact List.mem_append_left _ (by simp [h])
    · have eq : j=oddLit v := Fin.ext (by change j.val=j.val/2+j.val/2+1;omega)
      rw [eq,Polarity.swap_odd] at h
      rw [eq]
      exact List.mem_append_right _ (by simp [h])

/-- Bounded integer literals of the sender on the same declared universe;
their order is that of the physically emitted canonical code list. -/
def typedCodes (x : UnitsRequest) : List (Fin (2*x.vars)) :=
  (codes x).attach.map (fun z=>⟨z.val,codes_fit x z.val z.prop⟩)

def clause (x : UnitsRequest) : Cl (Fin x.vars) :=
  ((typedCodes x).map (Polarity.sourceName x.vars).symm).toFinset

theorem typed_vals (x : UnitsRequest) :
    (typedCodes x).map Fin.val=codes x := by
  unfold typedCodes
  rw [List.map_map]
  exact List.attach_map_subtype_val _

theorem semantics (x : UnitsRequest) : clause x=transportClause (actualLitEquiv x.vars) x.H := by
  ext literal
  let j:=Polarity.sourceName x.vars literal
  have bridge : actualLitEquiv x.vars (Polarity.swap x.vars j)=literal := by
    simp [j,Polarity.swap]
  constructor
  · intro h
    have mem : literal∈(typedCodes x).map (Polarity.sourceName x.vars).symm := List.mem_toFinset.mp h
    obtain ⟨i,in_,same⟩:=List.mem_map.mp mem
    have eq : i=j := by
      apply (Polarity.sourceName x.vars).symm.injective
      rw [same]
      simp [j]
    have code : j.val∈codes x := by
      rw [←typed_vals x]
      exact List.mem_map.mpr ⟨i,in_,congrArg Fin.val eq⟩
    exact Finset.mem_map.mpr ⟨Polarity.swap x.vars j,(code_member x j).mp code,bridge⟩
  · intro h
    obtain ⟨i,in_,same⟩:=Finset.mem_map.mp h
    have eq : i=Polarity.swap x.vars j := (actualLitEquiv x.vars).injective (same.trans bridge.symm)
    have cj : j.val∈codes x := (code_member x j).mpr (eq ▸ in_)
    rw [←typed_vals x] at cj
    obtain ⟨q,qmem,xq⟩:=List.mem_map.mp cj
    have qq : q=j := Fin.ext xq
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨q,qmem,by simp [qq,j]⟩

#print axioms semantics
#print axioms codes_fit
#print axioms codes_len
#print axioms code_member
end ETHSharpOuter.SparseDfs.Flower.CanonicalSource
