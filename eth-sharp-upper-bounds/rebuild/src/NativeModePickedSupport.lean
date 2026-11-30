import NativeModeGlobalCode
import NativeModeIncidenceCover
import NativeBalancedBlock

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open NativeBucket.Width.Menu (Slot sAt leftOwner rightOwner)
open NativeBucket.Width.NativeModeMetadata (Mode Choices Choice)
open NativeHighTerm (mask)

def loadedBit (m : Mode) (w : Choices m) (c : BlockPos m) : Bool :=
  (w c.1).bits.get (Fin.cast (ChoiceWord.bits_length (w c.1)).symm c.2)

def chosenSlots (m : Mode) (w : Choices m) (q : Slot m.a) :
    Finset (Fin (sAt m.a m.d q).b.Ngh) :=
  Finset.univ.filter (fun i=>loadedBit m w ⟨q,i⟩=true)

theorem chosen_mask (m : Mode) (w : Choices m) (q : Slot m.a) :
    mask (chosenSlots m w q)=(w q).bits := by
  apply List.ext_getElem
  · rw [show (mask (chosenSlots m w q)).length=(sAt m.a m.d q).b.Ngh by simp [mask],
      ChoiceWord.bits_length]
  · intro i hi hj
    simp only [mask,List.getElem_ofFn,chosenSlots,Finset.mem_filter,Finset.mem_univ,
      true_and,loadedBit,List.get_eq_getElem,Fin.coe_cast]
    exact Bool.eq_iff_iff.mpr ⟨of_decide_eq_true, decide_eq_true⟩

theorem countP_id_eq_count_true (s : List Bool) :
    s.countP id = s.count true := by
  induction s with
  | nil => rfl
  | cons b r h =>
    cases b <;> simp [h]

theorem chosen_card (m : Mode) (w : Choices m) (q : Slot m.a) :
    (chosenSlots m w q).card=m.d q := by
  rw [←NativeBalancedBlock.mask_card,chosen_mask,countP_id_eq_count_true,
    ChoiceWord.bits_count_true]

def toSourceSupport (m : Mode) (w : Choices m) : Finset (Incidence m.a.q) :=
  ((Finset.univ : Finset (BlockPos m)).filter (fun c=>loadedBit m w c=true)).map
    (originalIncidenceEquiv m).toEmbedding

theorem in_source_support (m : Mode) (w : Choices m) (c : BlockPos m) :
    occurrence m c∈toSourceSupport m w ↔ loadedBit m w c=true := by
  unfold toSourceSupport
  change ((originalIncidenceEquiv m).toEmbedding c ∈ _ ↔ _)
  rw [Finset.mem_map_equiv]
  simp

/-- The n-th valid source rank bit counted in one block is literally the
same incidence in the uncompressed source. Degree fibres therefore
count actual chosen incidences once, not two endpoint labels. -/
theorem source_degree (m : Mode) (w : Choices m) (q : Slot m.a) :
    (blockSupport (fun e : Incidence m.a.q=>(leftOwner m.a e.val.1,rightOwner m.a e.val.2))
      (toSourceSupport m w) q).card=m.d q := by
  let E : Fin (sAt m.a m.d q).b.Ngh ↪ Incidence m.a.q :=
    (Function.Embedding.sigmaMk q).trans (originalIncidenceEquiv m).toEmbedding
  have same : (chosenSlots m w q).map E =
      blockSupport (fun e : Incidence m.a.q=>(leftOwner m.a e.val.1,rightOwner m.a e.val.2))
        (toSourceSupport m w) q := by
    ext e
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact (mem_blockSupport ..).mpr ⟨(in_source_support m w ⟨q,i⟩).mpr
        (Finset.mem_filter.mp hi).2,occurrence_block m ⟨q,i⟩⟩
    · intro h
      obtain ⟨hs,hb⟩ := (mem_blockSupport ..).mp h
      obtain ⟨c,rfl⟩ := (originalIncidenceEquiv m).surjective e
      change (leftOwner m.a (occurrence m c).val.1,rightOwner m.a (occurrence m c).val.2)=q at hb
      rw [occurrence_block] at hb
      rcases c with ⟨g,i⟩
      dsimp only at hb
      subst g
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (in_source_support m w ⟨q,i⟩).mp hs⟩,rfl⟩
  rw [←same,Finset.card_map,chosen_card]

theorem mask_injective (n : Nat) :
    Function.Injective (mask : Finset (Fin n)→List Bool) := by
  intro A B E
  have e := List.ofFn_injective E
  ext i
  exact decide_eq_decide.mp (congrFun e i)

theorem choice_bits_inj {N d : Nat} :
    Function.Injective (ChoiceWord.bits : ChoiceWord N d→List Bool) := by
  intro u
  induction u with
  | nil =>
    intro v _
    cases v
    rfl
  | skip a ih =>
    intro v h
    cases v with
    | skip b => exact congrArg ChoiceWord.skip (ih (congrArg List.tail h))
    | take b => simp [ChoiceWord.bits] at h
  | take a ih =>
    intro v h
    cases v with
    | skip b => simp [ChoiceWord.bits] at h
    | take b => exact congrArg ChoiceWord.take (ih (congrArg List.tail h))

theorem support_injective (m : Mode) : Function.Injective (toSourceSupport m) := by
  intro w u h
  funext q
  apply choice_bits_inj
  rw [←chosen_mask m w q,←chosen_mask m u q]
  congr 1
  ext i
  simp only [chosenSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← in_source_support m w,← in_source_support m u,h]

def fromSourceSlots (m : Mode) (S : Finset (Incidence m.a.q)) (q : Slot m.a) :
    Finset (Fin (sAt m.a m.d q).b.Ngh) :=
  Finset.univ.filter (fun i=>occurrence m ⟨q,i⟩∈S)

theorem source_slot_card (m : Mode) (S : Finset (Incidence m.a.q)) (q : Slot m.a) :
    (fromSourceSlots m S q).card =
      (blockSupport (fun e : Incidence m.a.q=>(leftOwner m.a e.val.1,rightOwner m.a e.val.2)) S q).card := by
  let E : Fin (sAt m.a m.d q).b.Ngh ↪ Incidence m.a.q :=
    (Function.Embedding.sigmaMk q).trans (originalIncidenceEquiv m).toEmbedding
  have h : (fromSourceSlots m S q).map E =
      blockSupport (fun e : Incidence m.a.q=>(leftOwner m.a e.val.1,rightOwner m.a e.val.2)) S q := by
    ext e
    constructor
    · intro j
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp j
      exact (mem_blockSupport ..).mpr ⟨(Finset.mem_filter.mp hi).2,occurrence_block m ⟨q,i⟩⟩
    · intro j
      obtain ⟨hs,hb⟩ := (mem_blockSupport ..).mp j
      obtain ⟨c,rfl⟩ := (originalIncidenceEquiv m).surjective e
      change (leftOwner m.a (occurrence m c).val.1,rightOwner m.a (occurrence m c).val.2)=q at hb
      rw [occurrence_block] at hb
      rcases c with ⟨g,i⟩
      dsimp only at hb
      subst g
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
  rw [←h,Finset.card_map]

def sourceFibre (m : Mode) :=
  {S : Finset (Incidence m.a.q) //
    ∀ q : Slot m.a,(blockSupport
      (fun e : Incidence m.a.q=>(leftOwner m.a e.val.1,rightOwner m.a e.val.2)) S q).card=m.d q}

theorem exact_source_choices (m : Mode) (S : sourceFibre m) :
    ∃ w : Choices m,toSourceSupport m w=S.val := by
  classical
  have wq (q : Slot m.a) : ∃ w : Choice m q,w.bits=mask (fromSourceSlots m S.val q) := by
    have hcard : (fromSourceSlots m S.val q).card=m.d q :=
      (source_slot_card m S.val q).trans (S.property q)
    have hlen : (mask (fromSourceSlots m S.val q)).length=(sAt m.a m.d q).b.Ngh :=
      List.length_ofFn
    have hn : (mask (fromSourceSlots m S.val q)).count true=m.d q := by
      rw [←countP_id_eq_count_true,NativeBalancedBlock.mask_card,hcard]
    exact exact_choice_bits _ hlen hn
  let w : Choices m := fun q=>Classical.choose (wq q)
  have at_q (q : Slot m.a) : chosenSlots m w q=fromSourceSlots m S.val q := by
    apply mask_injective
    rw [chosen_mask]
    exact Classical.choose_spec (wq q)
  refine ⟨w,?_⟩
  ext e
  obtain ⟨⟨q,i⟩,rfl⟩ := (originalIncidenceEquiv m).surjective e
  change occurrence m ⟨q,i⟩∈toSourceSupport m w ↔ occurrence m ⟨q,i⟩∈S.val
  rw [in_source_support]
  have b : i∈chosenSlots m w q ↔ loadedBit m w ⟨q,i⟩=true := by
    simp [chosenSlots]
  apply b.symm.trans
  rw [at_q]
  simp [fromSourceSlots]

def supportEquiv (m : Mode) : Choices m ≃ sourceFibre m :=
  Equiv.ofBijective (fun w=>⟨toSourceSupport m w,source_degree m w⟩)
    ⟨fun _ _ e=>support_injective m (congrArg Subtype.val e),
      fun S=>by obtain ⟨w,h⟩:=exact_source_choices m S; exact ⟨w,Subtype.ext h⟩⟩

#print axioms support_injective
#print axioms source_slot_card
#print axioms exact_source_choices
#print axioms supportEquiv
#print axioms chosen_mask
#print axioms chosen_card
#print axioms in_source_support
#print axioms source_degree
end SharpETH.Compact.NativeSourceCount
