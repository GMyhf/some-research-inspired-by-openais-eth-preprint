import NativeModeRightSourceValue
import NativeModeEndpointMembership
import NativeModeFibreReindex

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open NativeBucket.Width.Menu (leftOwner rightOwner)
open NativeBucket.Width.NativeModeMetadata
open NativeDescriptorMonomials
open Paper7 NativeModeJetResponse

private theorem zipped_true_iff {α : Type} (xs : List α) (bits : List Bool) (e : α) :
    (e,true) ∈ xs.zip bits ↔
      ∃ i : Fin xs.length, xs.get i = e ∧ bits[i.val]?.getD false = true := by
  rw [List.mem_iff_get]
  constructor
  · rintro ⟨i,hi⟩
    have hi' : i.val < min xs.length bits.length := by simpa using i.isLt
    refine ⟨⟨i.val,(Nat.lt_min.mp hi').1⟩, ?_, ?_⟩
    · exact congrArg Prod.fst (by simpa only [List.get_eq_getElem,List.getElem_zip] using hi)
    · rw [List.getElem?_eq_getElem (Nat.lt_min.mp hi').2]
      exact congrArg Prod.snd (by simpa only [List.get_eq_getElem,List.getElem_zip] using hi)
  · rintro ⟨i,he,hb⟩
    have hb' : i.val < bits.length := by
      by_cases h : i.val < bits.length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at hb
        cases hb
    refine ⟨⟨i.val, by simpa using Nat.lt_min.mpr ⟨i.isLt,hb'⟩⟩, ?_⟩
    rw [List.getElem?_eq_getElem hb'] at hb
    simp only [List.get_eq_getElem,List.getElem_zip]
    exact Prod.ext he hb

/-- The original variables forced by a chosen incidence in a given right block. -/
def rightSupportVars (m : Mode) (S : Finset (Incidence m.a.q)) (g : Fin m.a.J) :
    Finset (Fin m.a.q.n) :=
  (S.filter (fun e => rightOwner m.a e.val.2 = g)).image (fun e => e.val.2)

theorem actual_right_origin_vars (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    (rightOriginMask a w g).image
      (fun i => ((rightGroupOrdered (rightSourceBucket (a.inp g))).get i).2) =
      rightSupportVars a.m (toSourceSupport a.m w) g := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨i,hi,hv⟩ := Finset.mem_image.mp h
    let b := rightSourceBucket (a.inp g)
    let e := (rightGroupOrdered b).get i
    have hb : (a.rightJob g (encodedRoot a.m w)).mask[i.val]?.getD false = true :=
      (Finset.mem_filter.mp hi).2
    have hz := (zipped_true_iff _ _ e).mpr ⟨i,rfl,hb⟩
    obtain ⟨j,k,hraw,hbit⟩ := (actual_right_selected_occurrence a w g e).mp hz
    let c : BlockPos a.m := ⟨a.m.slot true g j,k⟩
    let o := occurrence a.m c
    have ho : (o.val.1.val,o.val.2) = e := (occurrence_exact a.m c).trans hraw
    have hs : o ∈ toSourceSupport a.m w := (in_source_support a.m w c).mpr hbit
    have hg : rightOwner a.m.a o.val.2 = g := by
      change endpoint true (leftOwner a.m.a o.val.1,rightOwner a.m.a o.val.2)=g
      rw [occurrence_block a.m c]
      exact a.m.slot_home true g j
    exact Finset.mem_image.mpr ⟨o,Finset.mem_filter.mpr ⟨hs,hg⟩,(congrArg Prod.snd ho).trans hv⟩
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    have hz := (actual_right_source_membership a w g e).mpr (Finset.mem_filter.mp he)
    obtain ⟨i,hi,hb⟩ := (zipped_true_iff _ _ _).mp hz
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,congrArg Prod.snd hi⟩

/-- Actual right callback agrees with the native source-support slice. -/
theorem actual_right_value_on_source_support (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    rightValue (a.rightJob g (encodedRoot a.m w)) =
    (2 : Jet (a.rightJob g (encodedRoot a.m w)).p (a.rightJob g (encodedRoot a.m w)).ell) ^
      ((rightSourceBucket (a.inp g)).varsBlock.set.card -
        (rightSupportVars a.m (toSourceSupport a.m w) g).card) := by
  rw [actual_right_source_value,actual_right_origin_vars]

/-- Canonical right factor in the grouped source-count endpoint. -/
theorem actual_right_source_block_factor (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    rightValue (a.rightJob g (encodedRoot a.m w)) =
    (2 : Jet (a.rightJob g (encodedRoot a.m w)).p (a.rightJob g (encodedRoot a.m w)).ell) ^
      ((blockSupport (rightOwner a.m.a) Finset.univ g).card -
        (blockSupport (rightOwner a.m.a) ((toSourceSupport a.m w).image variableEnd) g).card) := by
  classical
  have B : (rightSourceBucket (a.inp g)).varsBlock.set =
      blockSupport (rightOwner a.m.a) Finset.univ g := by
    ext v
    rw [mem_blockSupport]
    simp only [Finset.mem_univ, true_and]
    apply (NativeBalancedBlock.block_owner (rightSourceBucket (a.inp g)).varsBlock v).trans
    exact (Fin.ext_iff ..).symm
  have C : rightSupportVars a.m (toSourceSupport a.m w) g =
      blockSupport (rightOwner a.m.a) ((toSourceSupport a.m w).image variableEnd) g := by
    ext v
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨he,hg⟩ := Finset.mem_filter.mp he
      exact (mem_blockSupport ..).mpr ⟨Finset.mem_image.mpr ⟨e,he,rfl⟩,hg⟩
    · intro h
      obtain ⟨h,hg⟩ := (mem_blockSupport ..).mp h
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hg⟩,rfl⟩
  rw [actual_right_value_on_source_support,B,C]

private theorem retypeJet_two_pow {p e q f : Nat} (hp : p=q) (he : e=f) (n : Nat) :
    retypeJet hp he ((2 : Jet p e)^n) = (2 : Jet q f)^n := by
  cases hp
  cases he
  rfl

/-- The actual native callback, in the enclosing mode's fixed coefficient ring. -/
theorem actual_right_data_block_factor (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    a.dataValue (encodedRoot a.m w) (Fin.natAdd a.m.a.J g) =
    (2 : Jet a.p (a.d+1)) ^
      ((blockSupport (rightOwner a.m.a) Finset.univ g).card -
        (blockSupport (rightOwner a.m.a) ((toSourceSupport a.m w).image variableEnd) g).card) := by
  simp only [Environment.dataValue,Fin.addCases_right,actual_right_source_block_factor,retypeJet_two_pow]

#print axioms actual_right_data_block_factor

#print axioms actual_right_source_block_factor

#print axioms actual_right_origin_vars
#print axioms actual_right_value_on_source_support
end SharpETH.Compact.NativeSourceCount
