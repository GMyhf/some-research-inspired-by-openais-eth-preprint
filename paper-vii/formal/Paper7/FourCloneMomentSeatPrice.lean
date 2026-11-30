import Paper7.FourCloneMomentScoreWords
import Paper7.FourCloneMomentPlacement

/-! Sequential stable filtering, ranking and full-cell load scans for
the actual extreme-seat placement. Count the membership and rank
tests, including scanning all M identifiers for both priority lists. -/
namespace Paper7.FourCloneMoment.Seats
open NativePhysicalSlots NativePhysicalSlots.Packing SourceSeats
open scoped BigOperators
variable {E a:ℕ}
def sift {A:Type} (keep:A→Bool):List A→List A×ℕ
  | []=>([],1)
  | x::xs=>let r:=sift keep xs;(if keep x then x::r.1 else r.1,r.2+1)
theorem tested {A:Type} (keep:A→Bool) (xs:List A):(sift keep xs).1=xs.filter keep ∧ (sift keep xs).2=xs.length+1:=by
  induction xs with
  | nil=>simp [sift]
  | cons x xs ih=>cases h:keep x <;> simp [sift,h,ih]
def before {A:Type} [DecidableEq A] (find:A):List A→ℕ×ℕ
  | []=>(0,1)
  | x::xs=>if x=find then (0,1) else let r:=before find xs;(r.1+1,r.2+1)
theorem tested_rank {A:Type} [DecidableEq A] (x:A) (xs:List A):
    (before x xs).1=xs.idxOf x ∧ (before x xs).2≤xs.length+1:=by
  induction xs with
  | nil=>simp [before]
  | cons y ys ih=>
    by_cases eq_:y=x
    · simp [before,eq_]
    · simp [before,eq_,ih]
variable (tag:Fin E→Class a) (mark:Fin E→Bool)
def rankScan (e:Fin E):ℕ×ℕ:=
  let l:=sift (mask tag (tag e) mark true) (List.finRange E)
  let r:=sift (mask tag (tag e) mark false) (List.finRange E)
  let p:=before e (l.1++r.1);(p.1,l.2+r.2+p.2)
theorem actual_rank (e:Fin E):(rankScan tag mark e).1=(orderRank tag mark e).val ∧ (rankScan tag mark e).2≤3*E+3:=by
  let yes:=mask tag (tag e) mark true;let no:=mask tag (tag e) mark false
  let full:=List.finRange E
  have one:=tested yes full;have two:=tested no full
  have eq_:(sift yes full).1++(sift no full).1=ordered tag (tag e) mark:=by rw [one.1,two.1];rfl
  have bounded:load tag (tag e)≤E:=by
    change ((List.finRange E).filter _).length≤E
    simpa using List.length_filter_le (classMask tag (tag e)) (List.finRange E)
  have lookup:=tested_rank e (ordered tag (tag e) mark)
  unfold rankScan;change (before e ((sift yes full).1++(sift no full).1)).1=(ordered tag (tag e) mark).idxOf e ∧ (sift yes full).2+(sift no full).2+(before e ((sift yes full).1++(sift no full).1)).2≤_
  rw [eq_];refine ⟨lookup.1,?_⟩
  rw [one.2,two.2];have size:=ordered_length tag mark (tag e);have len:full.length=E:=List.length_finRange
  omega
def loadWork:ℕ:=∑i:Fin (classes a),((sift (classMask tag ((number a).symm i)) (List.finRange E)).2+1)
theorem peak_price:loadWork tag=classes a*(E+2):=by
  unfold loadWork;simp only [(tested _ _).2,List.length_finRange,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
theorem all_ranks:∑e:Fin E,(rankScan tag mark e).2≤E*(3*E+3):=by
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _=>(actual_rank tag mark e).2)
end Paper7.FourCloneMoment.Seats
#print axioms Paper7.FourCloneMoment.Seats.actual_rank
#print axioms Paper7.FourCloneMoment.Seats.peak_price
