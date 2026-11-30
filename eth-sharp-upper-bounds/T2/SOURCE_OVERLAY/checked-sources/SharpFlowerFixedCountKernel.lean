import SharpFlowerSourceKernel
import SharpFixedCanonicalDispatch
import NativeCountValue


set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalIngress
open Paper7.MainSparse
open SharpETH.Fixed
open SharpETH.Fixed.CodeNormalization
open SharpUpper.Canonical (Rows)

private theorem code_val {n : ℕ} (l : Lit (Fin n)) :
    (Polarity.sourceName n l).val=encodePair l := by
  obtain ⟨v,b⟩:=l
  cases b
  · rw [Polarity.sourceFalse]
    change v.val+v.val=2*v.val+0
    omega
  · rw [Polarity.sourceTrue]
    change v.val+v.val+1=2*v.val+1
    omega

private theorem encode_injective {n : ℕ} :
    Function.Injective (encodePair (n:=n)) := by
  intro l l' h
  apply (Polarity.sourceName n).injective
  apply Fin.ext
  rwa [code_val l,code_val l']

private theorem decoded_row_eq {n : ℕ} (r : List ℕ) (C : Cl (Fin n))
    (code : rowCodes r C) :
    (sourceSlots n r).map (Polarity.sourceName n).symm.toEmbedding=C := by
  ext l
  let i:=Polarity.sourceName n l
  have mem : i∈sourceSlots n r ↔ encodePair l∈r := by
    simp only [sourceSlots,Finset.mem_filter,Finset.mem_univ,true_and,i,code_val]
  constructor
  · intro h
    obtain ⟨j,hj,same⟩:=Finset.mem_map.mp h
    have e : j=i := by
      apply (Polarity.sourceName n).symm.injective
      exact same.trans ((Polarity.sourceName n).symm_apply_apply l).symm
    have hit := (mem.mp (e ▸ hj))
    obtain ⟨m,hm,o⟩:=(code (encodePair l)).mp hit
    exact (encode_injective o) ▸ hm
  · intro h
    have v := (code (encodePair l)).mpr ⟨l,h,rfl⟩
    exact Finset.mem_map.mpr ⟨i,mem.mpr v,(Polarity.sourceName n).symm_apply_apply l⟩

theorem logicalForm_eq_fixed (i : SharpETH.Fixed.CanonicalDispatch.Input) :
    logicalForm i.n i.rows=i.F := by
  ext C
  unfold logicalForm Polarity.sourceForm
  simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨S,⟨r,hr,rfl⟩,z⟩
    obtain ⟨D,hD,code⟩:=i.exactRows.1 r hr
    have a:=decoded_row_eq r D code
    rw [a] at z
    exact z ▸ hD
  · intro h
    obtain ⟨r,hr,code⟩:=i.exactRows.2 C h
    exact ⟨sourceSlots i.n r,⟨r,hr,rfl⟩,decoded_row_eq r C code⟩

private theorem same_models {V : Type} [DecidableEq V] (F : Form V) (a : V→Bool) :
    models F a ↔ sourceOK F a := by
  constructor
  · intro p C
    exact p C.val C.prop
  · intro p C h
    exact p ⟨C,h⟩

private theorem same_counts {V : Type} [DecidableEq V] [Fintype V] (F : Form V) :
    weight F (fun _=>(1:ℕ))=SharpETH.Fixed.sourceCount F := by
  classical
  let S : Finset (V→Bool) := Finset.univ.filter (models F)
  have terms : weight F (fun _=>(1:ℕ))=S.card := by
    unfold weight S
    rw [←Finset.sum_filter]
    simp
  rw [terms,SharpETH.Fixed.sourceCount]
  let e : {a : V→Bool // a∈S} ≃ {a : V→Bool // sourceOK F a} :=
    { toFun := fun a=>⟨a.val,(same_models F a.val).mp (Finset.mem_filter.mp a.prop).2⟩
      invFun := fun a=>⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(same_models F a.val).mpr a.prop⟩⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem canonicalCount_eq_fixed (i : SharpETH.Fixed.CanonicalDispatch.Input) :
    weight (logicalForm i.n i.rows) (fun _=>(1:ℕ))=SharpETH.Fixed.sourceCount i.F := by
  rw [logicalForm_eq_fixed]
  exact same_counts _

theorem canonicalCount_le (i : SharpETH.Fixed.CanonicalDispatch.Input) :
    weight (logicalForm i.n i.rows) (fun _=>(1:ℕ))≤2^i.n := by
  rw [canonicalCount_eq_fixed]
  simpa only [Fintype.card_fin] using SharpETH.Fixed.source_count_le i.F

theorem canonicalCount_fits_mask (i : SharpETH.Fixed.CanonicalDispatch.Input) :
    weight (logicalForm i.n i.rows) (fun _=>(1:ℕ))<2^(i.n+1) := by
  have pos := Nat.two_pow_pos i.n
  rw [pow_succ]
  have le_ := canonicalCount_le i
  omega

#print axioms logicalForm_eq_fixed
#print axioms canonicalCount_eq_fixed
#print axioms canonicalCount_fits_mask
end ETHSharpOuter.SparseDfs.Flower.CanonicalIngress

end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalIngress
open Paper7 Paper7.MainSparse
open Paper7.NativeDfsLeaf.MaskFile (mask)
open SharpETH.Fixed
open SharpETH.Fixed.CanonicalDispatch (Input)

def asSourceDomain (k : ℕ) (i : Input) (wide : ∀ r∈i.rows,r.length≤k) :
    SourceDomain k := ⟨(i.n,i.rows),by
  intro r hr
  refine ⟨wide r hr,?_⟩
  intro c hc
  have h := CodeNormalization.relation_legal i.n i.rows i.F i.exactRows r hr c hc
  omega⟩

theorem fixed_source_wire (k : ℕ) (i : Input) (wide : ∀ r∈i.rows,r.length≤k) :
    (sourceInput (asSourceDomain k i wide))=SharpETH.Fixed.CanonicalDispatch.src i := rfl

theorem fixed_source_count_word (k : ℕ) (i : Input) (wide : ∀ r∈i.rows,r.length≤k) :
    sourceCount (asSourceDomain k i wide)=mask (i.n+1) (SharpETH.Fixed.sourceCount i.F) := by
  change mask (i.n+1) (weight (logicalForm i.n i.rows) (fun _=>(1:ℕ)))=_
  rw [canonicalCount_eq_fixed]

/-- The actual n+1-bit sparse answer carries the same exact integer as
T1's trimmed output. This lemma does not perform the physical trim. -/
theorem fixed_mask_value (k : ℕ) (i : Input) (wide : ∀ r∈i.rows,r.length≤k) :
    SharpETH.Output.value (sourceCount (asSourceDomain k i wide)) =
      SharpETH.Fixed.sourceCount i.F := by
  rw [fixed_source_count_word]
  have h := SharpETH.Output.read_full (mask (i.n+1) (SharpETH.Fixed.sourceCount i.F))
  have len : (mask (i.n+1) (SharpETH.Fixed.sourceCount i.F)).length=i.n+1 :=
    Paper7.NativeDfsLeaf.MaskFile.size _ _
  have b := canonicalCount_fits_mask i
  rw [canonicalCount_eq_fixed] at b
  rw [len,show mask (i.n+1) (SharpETH.Fixed.sourceCount i.F)=
    BitStream.low (i.n+1) (SharpETH.Fixed.sourceCount i.F) [] from rfl,
    BitStream.low_inverse _ _ b []] at h
  exact (congrArg Prod.fst (Option.some.inj h)).symm

#print axioms fixed_source_wire
#print axioms fixed_source_count_word
#print axioms fixed_mask_value
end ETHSharpOuter.SparseDfs.Flower.CanonicalIngress
end

