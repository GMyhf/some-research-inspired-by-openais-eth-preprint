import Paper7.AlgebraPermissionExposedPairStream

/-! Each signed query has a uniquely decodable physical delimiter.
The empty string, genuine zero bytes and the entire fixed padding
region are distinguished. -/
namespace Paper7.PermissionExposedQueryWire
open PermissionExposedPairStream PermissionExposedWriteLoop

def word (xs:List Bool):=xs.flatMap (fun b=>[true,b])++[false]
def read:List Bool→Option (List Bool×List Bool)
  | false::tail=>some ([],tail)
  | true::b::tail=>do let q←read tail;return (b::q.1,q.2)
  | _=>none
theorem decoded (xs rest:List Bool):read (word xs++rest)=some (xs,rest):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>change (do let p←read (word xs++rest);return (x::p.1,p.2))=_
                  rw [ih];rfl
def pairAt (xs:List Bool) (i:ℕ):List Pair_:=
  let left:=xs[i]?.getD false;let right:=xs[i]?.getD true
  [(left==right,true),(left==right,left)]
def useful (xs:List Bool) (n:ℕ):=(List.range n).flatMap (pairAt xs)
def frame (xs:List Bool) (n:ℕ):=List.replicate n (false,false)++useful xs n++[(true,false)]

theorem raw_useful (xs:List Bool) (n:ℕ):raw (useful xs n)=tape (PermissionExposedFramedFile.chunk xs) n:=by
  simp only [raw,useful,tape,List.flatMap_assoc,pairAt,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
  rfl
theorem raw_frame (xs:List Bool) (n:ℕ):raw (frame xs n)=PermissionExposedProtectedFrame.bytes xs n:=by
  have joined (p q:List Pair_):raw (p++q)=raw p++raw q:=List.flatMap_append
  rw [frame,joined,joined,zeros,raw_useful]
  simp only [PermissionExposedProtectedFrame.bytes,PermissionExposedFramedFile.bytes,List.append_assoc];rfl

theorem selected_pairs (xs:List Bool) (n:ℕ) (fit:xs.length≤n):selected (useful xs n)=xs.flatMap (fun b=>[true,b]):=by
  induction n generalizing xs with
  | zero=>have eq:xs=[]:=List.length_eq_zero_iff.mp (by omega);subst xs;rfl
  | succ n ih=>
    have next_:∀(l:List Bool) (i:ℕ),pairAt l i.succ=pairAt (l.drop 1) i:=by
      intro l i;cases l <;> simp [pairAt]
    have step_:useful xs (n+1)=pairAt xs 0++useful (xs.drop 1) n:=by
      simp only [useful,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,next_]
    rw [step_,show selected (pairAt xs 0++useful (xs.drop 1) n)=selected (pairAt xs 0)++selected (useful (xs.drop 1) n) from List.flatMap_append]
    rw [ih (xs.drop 1) (by rw [List.length_drop];omega)]
    cases xs with
    | nil=>rfl
    | cons b tail=>cases b <;> rfl

theorem selected_frame (xs:List Bool) (n:ℕ) (fit:xs.length≤n):selected (frame xs n)=word xs:=by
  have joined (p q:List Pair_):selected (p++q)=selected p++selected q:=List.flatMap_append
  rw [frame,joined,joined,empty_,List.nil_append,selected_pairs xs n fit];rfl
theorem frame_length (xs:List Bool) (n:ℕ):(frame xs n).length=3*n+1:=by
  have sizes:=raw_length (frame xs n)
  rw [raw_frame,PermissionExposedProtectedFrame.span] at sizes;omega

#print axioms decoded
#print axioms selected_frame
end Paper7.PermissionExposedQueryWire
