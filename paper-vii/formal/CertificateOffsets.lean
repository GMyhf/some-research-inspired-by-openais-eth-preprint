import CertificateBytes
namespace Paper7.DiagonalFrontend.CertificateOffsets
open CertificateBytes

def zeros (offset : Nat) (b : List Bool) : List Nat :=
  (b.zipIdx offset).filterMap (fun (bit,i)=>if bit then none else some i)

theorem zeros_cons_false (offset : Nat) (bs : List Bool) :
    zeros offset (false::bs)=offset::zeros (offset+1) bs := rfl
theorem zeros_cons_true (offset : Nat) (bs : List Bool) :
    zeros offset (true::bs)=zeros (offset+1) bs := rfl
theorem zeros_skip (offset n : Nat) (bs : List Bool) :
    zeros offset (List.replicate n true++bs)=zeros (offset+n) bs := by
  induction n generalizing offset with
  | zero=>rfl
  | succ n ih=>
    rw [List.replicate_succ,List.cons_append,zeros_cons_true,ih]
    congr 1
    omega
theorem zeros_record (offset x : Nat) (xs : List Nat) :
    zeros offset (numbers (x::xs))=(offset+x)::zeros (offset+x+1) (numbers xs) := by
  change zeros offset ((List.replicate x true++[false])++numbers xs)=_
  rw [List.append_assoc,zeros_skip]
  rfl
def ends (start : Nat) : List Nat→List Nat
  | [] => []
  | a::as => (start+a)::ends (start+a+1) as
theorem encoded (start : Nat) (xs : List Nat) :
    zeros start (numbers xs) = ends start xs := by
  induction xs generalizing start with
  | nil=>rfl
  | cons a as ih=>rw [zeros_record,ends,ih]
theorem exact_len (start : Nat) (xs : List Nat) : (ends start xs).length=xs.length := by
  induction xs generalizing start with
  | nil=>rfl
  | cons a as ih=>simp [ends,ih]
theorem sentinel_distance (start : Nat) (xs : List Nat) (i : Nat)
    (hi : i<xs.length) :
    let pts := start :: ends (start+1) xs
    let l := pts[i]?.getD 0
    let r := pts[i+1]?.getD 0
    r-l-1=xs[i] := by
  induction xs generalizing start i with
  | nil=>simp at hi
  | cons x xs ih=>
    cases i with
    | zero=>simp [ends]; omega
    | succ i=>
      have hs : i<xs.length := by simp at hi; omega
      have q:=ih (start+1+x) i hs
      simpa only [ends,List.getElem?_cons_succ,List.getElem_cons_succ] using q
theorem enumerate (xs : List Bool) :
    xs.zipIdx=(List.finRange xs.length).map (fun i=>(xs[i],i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i a b
    rw [List.getElem_zipIdx,List.getElem_map,List.getElem_finRange]
    simp
theorem finite_mask (xs : List Bool) :
    ((List.finRange xs.length).filter (fun i=> !xs[i])).map Fin.val = zeros 0 xs := by
  unfold zeros
  rw [enumerate,List.filterMap_map,←List.filterMap_eq_filter,List.map_filterMap]
  apply congrArg (fun fn=>List.filterMap fn (List.finRange xs.length))
  funext i
  change Option.map Fin.val (Option.guard (fun j=> !xs[j]) i) =
    (if xs[i] then none else some i.val)
  cases z:xs[i]
  · simp [Option.guard,z]
  · simp [Option.guard,z]
#print axioms encoded
#print axioms sentinel_distance
#print axioms finite_mask
end Paper7.DiagonalFrontend.CertificateOffsets
