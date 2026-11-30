import TrackedLocalCall
import Paper7.NativeDfsArchiveBook

/-! The consumer's exact archive byte format is the append-only stamp
of canonical row bytes, in ascending y order. This is a producer-
consumer format equality, not a printer for arbitrary row bytes. -/
noncomputable section
namespace SharpETH.Compact.TrackBankEncoding
open Paper7
open NativeDfsControl.Archive
open TrackedLocalCall

theorem bytes (p d Y : ℕ) (y : Fin (Y+1)) :
    (archive p d Y y).bank = (List.range (Y+1)).flatMap
      (fun j => stamp (List.ofFn (key Y j)) (TrackedTable.row p d j)) := by
  let W := (d+1)*p
  change (List.range ((Y+1)*W)).flatMap
    (fun i => List.ofFn (key Y (i/W)) ++ [((TrackedTable.row p d (i/W))[i%W]?).getD false]) = _
  rw [←PermissionCompanionPrint.rect (Y+1) W,List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _ 
  rw [List.flatMap_map]
  unfold stamp
  have same : (List.range W).map (fun r => ((TrackedTable.row p d j)[r]?).getD false) =
      TrackedTable.row p d j := by
    apply List.ext_getElem
    · simp [W,TrackedTable.row_bytes]
    · intro i _ hi
      simp [List.getElem?_eq_getElem hi]
  conv_rhs => rw [←same]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro r hr
  have rb := List.mem_range.mp hr
  have w : 0<W := (Nat.zero_le r).trans_lt rb
  have div : (j*W+r)/W=j := by
    rw [Nat.mul_comm j W,Nat.mul_add_div w,Nat.div_eq_of_lt rb,Nat.add_zero]
  have rem : (j*W+r)%W=r := Nat.mul_add_mod_of_lt rb
  change List.ofFn (key Y ((j*W+r)/W)) ++
      [((TrackedTable.row p d ((j*W+r)/W))[(j*W+r)%W]?).getD false] = _
  rw [div,rem]

#print axioms bytes
end SharpETH.Compact.TrackBankEncoding