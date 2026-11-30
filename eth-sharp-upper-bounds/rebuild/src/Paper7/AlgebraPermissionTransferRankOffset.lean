import Paper7.AlgebraPermissionTransferRankList

/-! Count preceding complete slabs and lines in the actual
triangular column enumeration, and identify its queried column. -/
namespace Paper7.PermissionTransferRankOffset
open PermissionTransferIndices PermissionTransferRank PermissionTransferRankList

def prefix_ (f:ℕ→List α) (i:ℕ):=((List.range i).flatMap f).length
def ordinal (h i j k:ℕ):=prefix_ (slab h) i+(prefix_ (line h i) j+k)

theorem count_prefix (m k i:ℕ) (f:ℕ→List α) (sizes:∀j:ℕ,j≤m → (f j).length=(m-j+k).choose k) (hi:i≤m+1):
    prefix_ f i+(m+k+1-i).choose (k+1)=(m+k+1).choose (k+1):=by
  induction i with
  | zero=>simp [prefix_]
  | succ i ih=>
    have ok:i≤m:=by omega
    have prev:=ih (by omega)
    have eq:prefix_ f (i+1)=prefix_ f i+(f i).length:=by simp [prefix_,List.range_succ]
    have pos:m+k+1-i=(m-i+k)+1:=by omega
    have stop:m+k+1-(i+1)=m-i+k:=by omega
    rw [eq,sizes i ok,stop,add_assoc,←Nat.choose_succ_succ',←pos]
    exact prev

theorem line_len (h i j:ℕ):(line h i j).length=h-i-j+1:=by simp [line]
theorem slab_len (h i:ℕ):(slab h i).length=(h-i+2).choose 2:=by
  let m:=h-i
  have z:=count_prefix m 1 (m+1) (line h i) (fun j _=>by rw [line_len,Nat.choose_one_right]) le_rfl
  have t:m+1+1-(m+1)=1:=by omega
  rw [t] at z
  simpa only [slab,prefix_,show (1:ℕ).choose 2=0 by decide,add_zero,m] using z

theorem outer (h i:ℕ) (ok:i≤h):prefix_ (slab h) i+(h-i+3).choose 3=(h+3).choose 3:=by
  have t:=count_prefix h 2 i (slab h) (fun j _=>slab_len h j) (by omega)
  simpa only [show h+2+1-i=h-i+3 by omega] using t
theorem inner (h i j:ℕ) (ok:i+j≤h):prefix_ (line h i) j+(h-i-j+2).choose 2=(h-i+2).choose 2:=by
  let m:=h-i
  have t:=count_prefix m 1 j (line h i) (fun b _=>by rw [line_len,Nat.choose_one_right]) (by dsimp [m];omega)
  simpa only [m,show h-i+1+1-j=h-i-j+2 by omega] using t

theorem lookup (f:ℕ→List α) (n i j:ℕ) (hi:i<n) (hj:j<(f i).length):
    ((List.range n).flatMap f)[prefix_ f i+j]?=(f i)[j]?:=by
  let b:=n-(i+1)
  have eq:n=(i+1)+b:=by dsimp [b];omega
  have L:(List.range n).flatMap f=((List.range i).flatMap f)++(f i++((List.range b).map ((i+1)+·)).flatMap f):=by
    conv_lhs=>rw [eq,List.range_add,List.flatMap_append,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact List.append_assoc ..
  rw [L,List.getElem?_append_right (by unfold prefix_;omega)]
  rw [show prefix_ f i+j-((List.range i).flatMap f).length=j by unfold prefix_;omega,List.getElem?_append_left hj]

theorem found (h i j k:ℕ) (ok:i+j+k≤h):(tri h)[ordinal h i j k]?=some (i,j,k):=by
  have ij:i+j≤h:=by omega
  have valid:k<(line h i j).length:=by rw [line_len];omega
  have inn:((List.range (h-i+1)).flatMap (line h i))[prefix_ (line h i) j+k]?=some (i,j,k):=by
    rw [lookup _ _ _ _ (by omega) valid,line,List.getElem?_map,List.getElem?_range (by omega)];rfl
  obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp inn
  rw [tri,ordinal,lookup _ _ _ _ (by omega) bound]
  exact inn

theorem natural_inj (h:ℕ):Function.Injective (natural (h:=h)):=by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ e
  exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Prod.ext (Fin.ext (congrArg (fun q=>q.2.1) e)) (Fin.ext (congrArg (fun q=>q.2.2) e)))

theorem exact_index {h:ℕ} (t:Fin (list h).length):let s:=get t
    ordinal h s.val.1 s.val.2.1 s.val.2.2=t.val:=by
  let s:=get t
  have returned:=found h s.val.1 s.val.2.1 s.val.2.2 s.property
  rw [←triangular,List.getElem?_map] at returned
  let p:=ordinal h s.val.1 s.val.2.1 s.val.2.2
  have rk:p<(list h).length:=by
    by_contra! no
    rw [List.getElem?_eq_none (by exact no)] at returned
    cases returned
  have r:(list h).get ⟨p,rk⟩=s.val:=by
    apply natural_inj h
    rw [List.getElem?_eq_getElem rk] at returned
    exact Option.some.inj returned
  exact congrArg Fin.val ((List.nodup_iff_injective_get.mp ((grid_nodup h).filter _)) r)

#print axioms found
#print axioms exact_index
end Paper7.PermissionTransferRankOffset
