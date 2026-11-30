import Paper7.AlgebraTapeInput
import Mathlib.Data.Finset.Sort

/-! Select the actual tape boundary just after each middle-third arc
pin in spatial order. Different indices give different boundaries
and exactly the claimed number of red physical arcs. -/

namespace Paper7.TapeInput
open OneTape TourSampling Finset MainAverage
open scoped Classical BigOperators
variable {n:ℕ} (loc:Edge n ↪ ℤ)
abbrev m (n:ℕ):=Fintype.card (Edge n)
def points:Finset ℤ:=univ.map loc

noncomputable def chart:Edge n ≃ ↥(points loc):=Equiv.ofBijective (fun e=>⟨loc e,mem_map.mpr ⟨e,mem_univ _,rfl⟩⟩)
  ⟨fun x y h=>loc.injective (congrArg Subtype.val h),fun p=>by obtain ⟨e,_,he⟩:=mem_map.mp p.property;exact ⟨e,Subtype.ext he⟩⟩

def ordered:Fin (m n) ≃o ↥(points loc):=(points loc).orderIsoOfFin (by simp [points,m])
noncomputable def rank:Edge n ≃ Fin (m n):=(chart loc).trans (ordered loc).symm.toEquiv
def boundary (j:Fin (m n)):ℤ:=(ordered loc j).val

theorem rank_pos (e:Edge n):(ordered loc (rank loc e)).val=loc e:=by
  change ((ordered loc) ((ordered loc).symm ((chart loc) e))).val=_
  rw [OrderIso.apply_symm_apply];rfl

theorem mass (j:Fin (m n)):Fintype.card {e:Edge n // side (boundary loc j) (loc e)=true}=j.val+1:=by
  have same (e:Edge n):side (boundary loc j) (loc e)=true↔rank loc e≤j:=by
    change decide (loc e≤(ordered loc j).val)=true↔_
    rw [decide_eq_true_eq,←rank_pos loc e]
    exact (ordered loc).le_iff_le
  let a: {e:Edge n //side (boundary loc j) (loc e)=true} ≃ {i:Fin (m n) //i≤j}:=
    (rank loc).subtypeEquiv same
  let d:{i:Fin (m n) //i≤j} ≃ Fin (j.val+1):=
    {toFun:=fun i=>⟨i.val.val,by have:=i.property;omega⟩
     invFun:=fun t=>⟨⟨t.val,by have:=t.isLt;have:=j.isLt;omega⟩,by change t.val≤j.val;omega⟩
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  exact (Fintype.card_congr (a.trans d)).trans (Fintype.card_fin _)

theorem colour_fraction (h:ℤ):mean (colorWeight (colour loc h))=
    (Fintype.card {e:Edge n //side h (loc e)=true}:ℚ)/m n:=by
  unfold mean;rw [←(CopyCuts.arrows (n+1)).sum_comp,←Fintype.card_congr (CopyCuts.arrows (n+1))]
  have one(e:Edge n):colorWeight (colour loc h) (CopyCuts.arrows (n+1) e)=indicator (side h (loc e)=true):=by
    change ((colour loc h (e.val.1,e.val.2)).toNat:ℚ)=_
    rw [show colour loc h (e.val.1,e.val.2)=side h (loc e) from at_edge loc h e]
    cases z:side h (loc e) <;> simp [indicator]
  simp_rw [one];rw [sum_indicator_card]

def middle (i:Fin (m n/3)):Fin (m n):=⟨m n/3+i.val,by omega⟩
def cuts:Fin (m n/3) ↪ ℤ:=
  {toFun:=fun i=>boundary loc (middle i)
   inj':=fun i j e=>by
     have eq:middle i=middle j:=(ordered loc).injective (Subtype.ext e)
     have v:=congrArg Fin.val eq;change m n/3+i.val=m n/3+j.val at v;exact Fin.ext (Nat.add_left_cancel v)}

theorem balanced (i:Fin (m n/3)):
    (1:ℚ)/3≤mean (colorWeight (colour loc (cuts loc i))) ∧ mean (colorWeight (colour loc (cuts loc i)))≤2/3:=by
  rw [colour_fraction]
  change (1:ℚ)/3≤Fintype.card {e:Edge n //side (boundary loc (middle i)) (loc e)=true}/m n ∧ Fintype.card {e:Edge n //side (boundary loc (middle i)) (loc e)=true}/(m n:ℚ)≤2/3
  rw [mass]
  have val:(middle i).val=m n/3+i.val:=rfl
  have low:m n≤3*((middle i).val+1):=by rw [val];omega
  have high:3*((middle i).val+1)≤2*m n:=by rw [val];omega
  have mp:0<(m n:ℚ):=by exact_mod_cast (show 0<m n by have:=i.isLt;omega)
  constructor
  · apply (div_le_div_iff₀ (by norm_num) mp).mpr;rw [one_mul];exact_mod_cast (by omega:m n≤((middle i).val+1)*3)
  · apply (div_le_div_iff₀ mp (by norm_num)).mpr;exact_mod_cast (by omega:((middle i).val+1)*3≤2*m n)

#print axioms mass
#print axioms colour_fraction
#print axioms balanced
end Paper7.TapeInput
