import FramedRecordMap
import ChainLoopCallback
import PackedOccurrenceOrdinals

namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files

private theorem if_empty_computes {I : Type} {s t y z : I → Word}
    (test : Computes s t) (yes : Computes s y) (no : Computes s z) :
    Computes s (fun i=>if (t i).length=0 then y i else z i) := by
  let p := copy (fun i=>pair (t i) (pair (y i) (z i)))
  exact (test.both (yes.both no)).then_ (p.first.ifEmpty p.second.first p.second.second).computes

private theorem empty_serial_iff (keys : List Word) : (serial keys).length=0 ↔ keys=[] := by
  cases keys with
  | nil => simp [serial,SharpUpper.Canonical.serial]
  | cons k tail =>
    rw [serial_cons]
    simp [pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,CircuitLanguages.Fields.unary]

structure RowOwnerFrame where
  owner : Nat
  keys : List Word

def RowOwnerFrame.source (a : RowOwnerFrame) := pair (tally a.owner) (serial a.keys)

def RowOwnerFrame.res (a : RowOwnerFrame) :=
  serial (a.keys.map (fun key=>OccurrenceRecords.pack (a.owner,key)))

def RowOwnerFrame.safe (a : RowOwnerFrame) : List Word := if a.keys=[] then [[]] else a.keys

/-- Actual per-row owner packing, including the zero-degree equality rows:
they contribute no occurrence but still occupy an ordinal in the outer bank. -/
theorem pack_row_with_owner :
    Computes RowOwnerFrame.source RowOwnerFrame.res := by
  let src := RowOwnerFrame.source
  let p := copy src
  let ctx : RowOwnerFrame → Word := fun a=>tally a.owner
  let f : RowOwnerFrame → Word → Word := fun a key=>OccurrenceRecords.pack (a.owner,key)
  let indexed := fun z : Σ a : RowOwnerFrame, Fin a.safe.length=>pair (ctx z.1) (z.1.safe.get z.2)
  have valid (a : RowOwnerFrame) : 0<a.safe.length := by
    by_cases h : a.keys=[]
    · simp [RowOwnerFrame.safe,h]
    · have len : a.keys.length≠0 := fun z=>h (List.length_eq_zero_iff.mp z)
      simpa [RowOwnerFrame.safe,h] using Nat.pos_of_ne_zero len
  have map_ := map_framed_nonempty ctx RowOwnerFrame.safe valid f (copy indexed).computes
  have pad : Prints src (fun a=>serial a.safe) := by
    apply (p.second.ifEmpty (constant src (serial [[]])) p.second).congr
    intro a
    by_cases h : a.keys=[]
    · rw [if_pos ((empty_serial_iff a.keys).mpr h),RowOwnerFrame.safe,if_pos h]
    · rw [if_neg (fun z=>h ((empty_serial_iff a.keys).mp z)),RowOwnerFrame.safe,if_neg h]
  let cooked := (p.first.both pad).computes.then_ map_
  apply (if_empty_computes p.second.computes (constant src []).computes cooked).congr
  intro a
  by_cases h : a.keys=[]
  · rw [if_pos ((empty_serial_iff a.keys).mpr h)]
    simp [RowOwnerFrame.res,h,serial,SharpUpper.Canonical.serial]
  · rw [if_neg (fun z=>h ((empty_serial_iff a.keys).mp z))]
    simp [RowOwnerFrame.res,RowOwnerFrame.safe,h,f]

structure OwnerRows where
  rows : List (List Word)
  pos : 0<rows.length

def OwnerRows.source (a : OwnerRows) := serial (a.rows.map serial)

def OwnerRows.chunk (a : OwnerRows) (j : Nat) : Word :=
  if h : j<a.rows.length then
    (RowOwnerFrame.mk j (a.rows.get ⟨j,h⟩)).res
  else []

/-- Writes the physical flattened occurrences by actual record ordinal. -/
theorem physical_flatten_owners :
    Computes OwnerRows.source (fun a=>NativeDfsBatch.collected a.chunk a.rows.length) := by
  let ctx := OwnerRows.source
  let I := Σ a : OwnerRows, Fin a.rows.length
  let src : I → Word := fun z=>pair (ctx z.1) (tally z.2.val)
  let f : I → Σ l : List Word, Fin l.length :=
    fun z=>⟨z.1.rows.map serial,⟨z.2.val,by simpa only [List.length_map] using z.2.isLt⟩⟩
  let q := copy src
  have get : Computes src (fun z=>serial (z.1.rows.get z.2)) :=
    (read_serial.reindex f).congr (fun z=>by simp [Function.comp_apply,f,List.get_eq_getElem])
  let row : I → RowOwnerFrame := fun z=>⟨z.2.val,z.1.rows.get z.2⟩
  have cb : Computes src (fun z=>z.1.chunk z.2.val) := by
    apply ((q.second.computes.both get).then_ (pack_row_with_owner.reindex row)).congr
    rintro ⟨a,⟨j,h⟩⟩
    rw [OwnerRows.chunk,dif_pos h]
    rfl
  let loop := collect_rows ctx (fun a=>a.rows.length) OwnerRows.chunk (fun a=>a.pos) cb
  have count : Computes ctx (fun a=>tally a.rows.length) :=
    (count_framed_records.reindex (fun a : OwnerRows=>a.rows.map serial)).congr (fun a=>by
      rw [Function.comp_apply,List.length_map])
  exact ((copy ctx).computes.both count).then_ loop

#print axioms pack_row_with_owner
#print axioms physical_flatten_owners
end
end SharpETH.Fixed.Producer
