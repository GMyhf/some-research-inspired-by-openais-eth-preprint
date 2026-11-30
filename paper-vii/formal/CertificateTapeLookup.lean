import CertificateBytes
import CertificateOffsets
import Paper7.OrdinaryMenuFilterFiles
import Paper7.NativeDfsFileArguments

noncomputable section
namespace Paper7.DiagonalFrontend.CertificateTapeLookup
open NativeDfsControl.Files NativeValueOracle WordClass.Physical

abbrev HasOrdinal :=
  (x : List Bool) × Fin (NativePhysicalSlots.slots (fun j : Fin x.length=> !x[j])).length

def src (z : HasOrdinal) := pair z.1 (tally z.2.val)
def mark (z : HasOrdinal) (j : Fin z.1.length) : Bool := !z.1[j]
def delimiter (z : HasOrdinal) := NativePhysicalSlots.physical (mark z) z.2

theorem physical_delimiter :
    Prints src (fun z=>tally (delimiter z).val) := by
  have source : Prints src (fun z=>z.1) := (copy src).first
  have width := source.length_
  have ix : Prints src (fun z=>tally z.2.val) := (copy src).second
  have mask0 := source.then_ (substitute (fun z:HasOrdinal=>z.1) (fun x=>[!x]))
  have mask : Prints src (fun z=>List.ofFn (mark z)) := by
    apply mask0.congr
    intro z
    rw [←List.map_eq_flatMap]
    calc
      List.map (fun b=> !b) z.1 =
          List.map (fun b=> !b) (List.ofFn z.1.get) :=
        congrArg (List.map (fun b=> !b)) (List.ofFn_get z.1).symm
      _=List.ofFn (mark z) := by
        apply List.ext_getElem
        · simp
        · intro j h k
          rw [List.getElem_map,List.getElem_ofFn,List.getElem_ofFn]
          rfl
  exact OrdinaryMenuPublic.MaskFiles.locate mark width mask (fun z=>z.2) ix

section Records
open MainUniform Numbers CertificateOffsets
abbrev Record := (xs : List Nat) × Fin xs.length
def bytes (z : Record) := CertificateBytes.numbers z.1
def recordSrc (z : Record) := pair (bytes z) (tally z.2.val)
def sent (z : Record) := false::bytes z
def pts (z : Record) := 0::ends 1 z.1

theorem positions (z : Record) :
    (NativePhysicalSlots.slots (fun i : Fin (sent z).length => !(sent z)[i])).map Fin.val =
      pts z := by
  rw [NativePhysicalSlots.slots,finite_mask]
  change zeros 0 (false::CertificateBytes.numbers z.1)=_
  rw [zeros_cons_false,encoded]
  rfl

theorem slots_length (z : Record) :
    (NativePhysicalSlots.slots (fun i : Fin (sent z).length => !(sent z)[i])).length =
      z.1.length+1 := by
  have h := congrArg List.length (positions z)
  simpa [pts,exact_len] using h

def ordinal (z : Record) (b : Bool) : HasOrdinal :=
  ⟨sent z,⟨z.2.val+b.toNat,by
    rw [slots_length]
    have h := z.2.isLt
    cases b
    · change z.2.val+0<z.1.length+1
      omega
    · change z.2.val+1<z.1.length+1
      omega⟩⟩

theorem logical_delimiter (z : Record) (b : Bool) :
    (delimiter (ordinal z b)).val=(pts z)[z.2.val+b.toNat]?.getD 0 := by
  rw [←positions z,List.getElem?_map]
  have fit : z.2.val+b.toNat < (NativePhysicalSlots.slots (fun i : Fin (sent z).length => !(sent z)[i])).length :=
    (ordinal z b).2.isLt
  rw [List.getElem?_eq_getElem fit]
  rfl

theorem delim_file (b : Bool) : Num recordSrc (fun z=>(delimiter (ordinal z b)).val) := by
  have data : Prints recordSrc sent :=
    (constant recordSrc [false]).append (copy recordSrc).first
  have idx : Num recordSrc (fun z=>z.2.val+b.toNat) :=
    Capped.totalize
      (plus (copy recordSrc).second.computes (const recordSrc b.toNat))
  exact (data.both idx).then_ (physical_delimiter.reindex (fun z=>ordinal z b))

theorem record_value : Num recordSrc (fun z=>z.1[z.2]) := by
  apply (Capped.totalize (minus (minus (delim_file true).computes (delim_file false).computes)
    (const recordSrc 1))).congr
  intro z
  apply congrArg tally
  change (delimiter (ordinal z true)).val-(delimiter (ordinal z false)).val-1=z.1[z.2]
  rw [logical_delimiter,logical_delimiter]
  exact sentinel_distance 0 z.1 z.2.val z.2.isLt

end Records

#print axioms physical_delimiter
#print axioms record_value
end Paper7.DiagonalFrontend.CertificateTapeLookup


