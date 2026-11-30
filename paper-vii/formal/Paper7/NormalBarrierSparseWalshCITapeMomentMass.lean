import Paper7.NormalBarrierSparseWalshCITapeMomentKeys

/-! Each unmasked transform contributes its value to every matching
bit test. A flipped transform subtracts at exactly its own bit test.
These sums are over the enumerated records of the ordinary run. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.MomentRows
open NativeDfsControl.Files TapeSeed RawJobs

theorem clear_iff (p:Origin) (f:Fin (masks p)):f.val=0↔f=clear p:=⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩

def weight {t:ℕ} (p:Origin) (a:Fin (seeds p t)) (g:Fin (masks p)) (b:Fin (2^(p.B t))):ℤ:=
  (2:ℤ)^p.v*RawJobs.raw p a g b
def yield_ {t:ℕ} (p:Origin) (a:Fin (seeds p t)) (g f:Fin (masks p)) (b:Fin (2^(p.B t))):ℤ:=
  let z:=weight p a g b
  (if g=clear p then (if f=clear p then z+z else z) else 0)+
  (if g=f then (if f=clear p then 0 else -z) else 0)

theorem pos_value {t:ℕ} (p:Origin) (s a:Fin (seeds p t)) (f g h:Fin (masks p)) (i b:Fin (2^(p.B t))):
    SignedGroup.value (addr p s f i) (original (item p a g b) h.val)=
    if a=s ∧ h=f ∧ b=i then (if h=clear p then weight p a g b+weight p a g b else weight p a g b) else 0 := by
  simp only [SignedGroup.value,original,seed_item,base_item]
  change (if addr p a h b=addr p s f i then _ else _)=_
  simp only [identify,clear_iff,weight]

theorem neg_value {t:ℕ} (p:Origin) (s a:Fin (seeds p t)) (f g:Fin (masks p)) (i b:Fin (2^(p.B t))):
    SignedGroup.value (addr p s f i) (flipped (item p a g b))=
    if a=s ∧ g=f ∧ b=i then -weight p a g b else 0 := by
  simp only [SignedGroup.value,flipped,seed_item,mask_item,base_item]
  change (if addr p a g b=addr p s f i then _ else _)=_
  simp only [identify,weight]

theorem subtotal {t:ℕ} (p:Origin) (s a:Fin (seeds p t)) (f g:Fin (masks p)) (i b:Fin (2^(p.B t))):
    SignedGroup.mass (addr p s f i) (terms (item p a g b))=
    if a=s then (if b=i then yield_ p a g f b else 0) else 0 := by
  simp only [terms,mask_item,clear_iff]
  by_cases un:g=clear p
  · rw [if_pos un,SignedGroup.mass,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,pos_value]
    by_cases se:a=s <;>by_cases bi:b=i <;>by_cases zero:f=clear p <;>simp [se,bi,yield_,un,zero,eq_comm (a:=clear p) (b:=f)]
  · rw [if_neg un,SignedGroup.mass];simp only [List.map_singleton,List.sum_singleton,neg_value]
    by_cases se:a=s <;>by_cases bi:b=i <;>by_cases ff:g=f <;>simp_all [yield_]

def numerator {t:ℕ} (p:Origin) (s:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):ℤ:=
  if f=clear p then weight p s (clear p) i+weight p s (clear p) i else weight p s (clear p) i-weight p s f i

theorem total_mass {t:ℕ} (p:Origin) (s:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):
    SignedGroup.mass (addr p s f i) (all_ p t)=numerator p s f i := by
  let k:=addr p s f i
  have parts (xs:List (Raw t)):SignedGroup.mass k (xs.flatMap terms)=(xs.map (fun r=>SignedGroup.mass k (terms r))).sum:=by
    induction xs with
    | nil=>rfl
    | cons r rs ih=>simp only [List.flatMap_cons,SignedGroup.mass_append,List.map_cons,List.sum_cons,ih]
  rw [all_,parts,RawJobs.enumerated]
  simp only [List.map_flatten,List.sum_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn,k,subtotal]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [yield_,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases zero:f=clear p <;>simp [numerator,zero,sub_eq_add_neg]

end Paper7.NormalBarrier.SparseWalshCI.MomentRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.total_mass

