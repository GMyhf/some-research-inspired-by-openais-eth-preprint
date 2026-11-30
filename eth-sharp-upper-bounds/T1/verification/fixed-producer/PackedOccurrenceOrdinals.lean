import RaggedRecordReader
import NativeProducerAssembly
import FramedRecordCount
import LatestDictionary
import DictionaryIndex

/-! Prepared input is a physical list of tagged wire-occurrence records, not
a dictionary containing arbitrary oracle results. All ordinals are computed
from that list, including the dictionary size. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
local instance : BEq Word := instBEqOfDecidableEq

structure OccurrenceRecords where
  records : List (Nat × Word)
  pos : 0<records.length

def OccurrenceRecords.pack (p : Nat × Word) : Word := pair (tally p.1) p.2
def OccurrenceRecords.file (a : OccurrenceRecords) := serial (a.records.map pack)
def OccurrenceRecords.keys (a : OccurrenceRecords) := a.records.map Prod.snd
def OccurrenceRecords.keyChunk (a : OccurrenceRecords) (i : Nat) : Word :=
  if h : i<a.records.length then pair (a.records.get ⟨i,h⟩).2 [] else []

theorem keys_from_packed :
    Computes OccurrenceRecords.file (fun a=>serial a.keys) := by
  have count := count_framed_records.reindex (fun a : OccurrenceRecords=>a.records.map OccurrenceRecords.pack)
  let I := Σ a : OccurrenceRecords, Fin a.records.length
  let src : I → Word := fun z=>pair z.1.file (tally z.2.val)
  let f : I → Σ xs : List Word, Fin xs.length :=
    fun z=>⟨z.1.records.map OccurrenceRecords.pack,⟨z.2.val,by simpa only [List.length_map] using z.2.isLt⟩⟩
  have get : Computes src (fun z=>OccurrenceRecords.pack (z.1.records.get z.2)) := by
    apply (read_serial.reindex f).congr
    intro z
    simp [Function.comp_apply,f,List.get_eq_getElem]
  have cut : Computes src (fun z=>pair (tally (z.1.records.get z.2).1) (z.1.records.get z.2).2) := by
    apply get.congr
    intro i
    rfl
  have one := cut.second.both (constant src []).computes
  have cb : Computes src (fun z=>z.1.keyChunk z.2.val) := by
    apply one.congr
    rintro ⟨a,⟨j,hj⟩⟩
    rw [OccurrenceRecords.keyChunk,dif_pos hj]
  have loop := collect_rows OccurrenceRecords.file (fun a=>a.records.length)
    OccurrenceRecords.keyChunk (fun a=>a.pos) cb
  have ct : Computes OccurrenceRecords.file (fun a=>tally a.records.length) := by
    apply count.congr
    intro a
    rw [Function.comp_apply,List.length_map]
  have prep := (copy OccurrenceRecords.file).computes.both ct
  apply (prep.then_ loop).congr
  intro a
  unfold NativeDfsBatch.collected OccurrenceRecords.keys serial SharpUpper.Canonical.serial
  simp only [List.flatMap_map]
  rw [←List.map_coe_finRange a.records.length,List.flatMap_map]
  conv_rhs => rw [←List.finRange_map_get a.records,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  rw [OccurrenceRecords.keyChunk,dif_pos j.isLt]
  rfl

theorem dictionary_from_packed :
    Computes OccurrenceRecords.file (fun a=>serial a.keys.dedup) := by
  let f : OccurrenceRecords → DictionaryInput := fun a=>⟨a.keys, by simpa [OccurrenceRecords.keys] using a.pos⟩
  have k := keys_from_packed
  let c := k.then_ (count_framed_records.reindex OccurrenceRecords.keys)
  exact ((k.both c).both c).then_ (exact_dictionary.reindex f)

structure OccurrenceAddress where
  p : OccurrenceRecords
  i : Fin p.records.length

def OccurrenceAddress.source (a : OccurrenceAddress) := pair a.p.file (tally a.i.val)

theorem occurrence_pair_read :
    Computes OccurrenceAddress.source (fun a=>OccurrenceRecords.pack (a.p.records.get a.i)) := by
  let f : OccurrenceAddress → Σ xs : List Word, Fin xs.length :=
    fun z=>⟨z.p.records.map OccurrenceRecords.pack,⟨z.i.val,by simpa only [List.length_map] using z.i.isLt⟩⟩
  exact (read_serial.reindex f).congr (fun a=>by simp [Function.comp_apply,f,List.get_eq_getElem])

theorem left_owner_from_packed :
    Computes OccurrenceAddress.source (fun a=>tally (a.p.records.get a.i).1) :=
  (occurrence_pair_read.congr (fun _=>rfl)).first

theorem right_ordinal_from_packed :
    Computes OccurrenceAddress.source
      (fun a=>tally (a.p.keys.dedup.idxOf (a.p.records.get a.i).2)) := by
  let p := copy OccurrenceAddress.source
  have dict := p.first.computes.then_ (dictionary_from_packed.reindex OccurrenceAddress.p)
  have dim := dict.then_ (count_framed_records.reindex (fun a : OccurrenceAddress=>a.p.keys.dedup))
  have key : Computes OccurrenceAddress.source (fun a=>(a.p.records.get a.i).2) :=
    (occurrence_pair_read.congr (fun _=>rfl)).second
  let f : OccurrenceAddress → RankQuery := fun a=>
    ⟨a.p.keys.dedup,(a.p.records.get a.i).2,List.nodup_dedup _,List.mem_dedup.mpr
       (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)⟩
  exact ((dict.both key).both dim).then_ (compute_idxOf.reindex f)

#print axioms keys_from_packed
#print axioms dictionary_from_packed
#print axioms occurrence_pair_read
#print axioms left_owner_from_packed
#print axioms right_ordinal_from_packed
end
end SharpETH.Fixed.Producer


