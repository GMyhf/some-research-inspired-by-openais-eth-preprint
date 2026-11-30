import Paper7.NormalBarrierSparseWalshCITapeGroupSigned
import Paper7.NormalBarrierSparseWalshCITapeFixedPrefix

/-! The ordinary sorting key travels separately from each signed
bucket record. The permutation it induces is independent of the
values, and all files have linear volume in the number of rows. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SignedGroup
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
def ticket (w:ℕ) (r:Entry):TapeRadix.Record_:=(r.1,TapeGroup.bytes (wire w r))
def arranged (rs:List Entry):ℕ→List Entry
  | 0=>rs
  | n+1=>let s:=arranged rs n;let test:=fun r:Entry=>r.1[n]?.getD false
         s.filter (fun r=>test r==false)++s.filter (fun r=>test r==true)
theorem perm (rs:List Entry) (k:ℕ):(arranged rs k).Perm rs := by
  induction k with
  | zero=>exact .refl _
  | succ n ih=>
    let test:=fun r:Entry=>r.1[n]?.getD false
    have eq_:(arranged rs (n+1)).Perm (arranged rs n):=by
      simpa [arranged,test] using List.filter_append_perm (fun r=> !(test r)) (arranged rs n)
    exact eq_.trans ih

theorem sorted_tickets (w:ℕ) (rs:List Entry) (k:ℕ):
    TapeRadix.order (rs.map (ticket w)) k=(arranged rs k).map (ticket w) := by
  induction k with
  | zero=>rfl
  | succ n ih=>simp only [TapeRadix.order,TapeRadix.arrange,TapeRadix.group,ih,arranged,List.map_append,List.filter_map,TapeRadix.digit,ticket,Function.comp_def]

theorem sorted_bytes (w:ℕ) (rs:List Entry) (k:ℕ):
    TapeSort.output k (rs.map (ticket w))=Scratch.Map.records (((arranged rs k).map (wire w)).map TapeGroup.bytes) := by
  simp only [TapeSort.output,sorted_tickets,List.map_map,Function.comp_def,ticket]

def WeightBound (k:ℕ) (rs:List Entry):Prop:=∀r∈rs,r.1.length≤k
theorem total_count (c:Option Entry) (rs:List Entry):(sums c rs).length≤c.toList.length+rs.length := by
  induction rs generalizing c with
  | nil=>simp [sums]
  | cons r rs ih=>
    have tail:=ih (some (update c r))
    have first: (flush c r).length≤c.toList.length:=List.length_filter_le .. 
    simp only [sums,List.length_append,List.length_cons,Option.toList_some,List.length_nil] at tail ⊢
    omega

theorem sum_keys (k:ℕ) (c:Option Entry) (rs:List Entry) (start:Fits c k) (rows:WeightBound k rs):
    WeightBound k (sums c rs) := by
  induction rs generalizing c with
  | nil=>exact start
  | cons r rs ih=>
    intro a h
    have h':a∈flush c r++sums (some (update c r)) rs:=h
    rcases List.mem_append.mp h' with before|after
    · exact start a (List.mem_filter.mp before).1
    · apply ih (some (update c r)) _ (fun q h=>rows q (List.mem_cons_of_mem _ h)) a after
      intro q h;change q∈[update c r] at h;rw [List.mem_singleton.mp h,update_key];exact rows r (by simp)

def block (w k:ℕ):=4*k+2*w+3
theorem volume (w k:ℕ) (rs:List Entry) (small:WeightBound k rs):
    (Scratch.Map.records ((rs.map (wire w)).map TapeGroup.bytes)).length≤rs.length*block w k := by
  induction rs with
  | nil=>simp [Scratch.Map.records]
  | cons r rs ih=>
    have rk:=small r (by simp)
    have tail:=ih (fun q h=>small q (List.mem_cons_of_mem _ h))
    change (Scratch.Map.record (TapeGroup.bytes (wire w r))++Scratch.Map.records ((rs.map (wire w)).map TapeGroup.bytes)).length≤_
    rw [List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have head_:(Scratch.Map.record (TapeGroup.bytes (wire w r))).length≤block w k:=by
      simp only [Scratch.Map.record,List.length_append,List.length_singleton,Scratch.Map.pairs_size,row_size,block];omega
    omega

theorem encoded_volume (w k:ℕ) (rs:List Entry) (small:WeightBound k rs):
    (TapeRadix.file (rs.map (ticket w))).length≤rs.length*(3*k+w+3) := by
  induction rs with
  | nil=>simp [TapeRadix.file]
  | cons r rs ih=>
    have rk:=small r (by simp)
    have tail:=ih (fun q h=>small q (List.mem_cons_of_mem _ h))
    rw [List.map_cons,TapeRadix.file_cons,List.length_append,TapeSort.row_size,List.length_cons,Nat.add_mul,one_mul]
    change r.1.length+(TapeGroup.bytes (wire w r)).length+2+_≤_
    rw [row_size];omega

end Paper7.NormalBarrier.SparseWalshCI.SignedGroup
#print axioms Paper7.NormalBarrier.SparseWalshCI.SignedGroup.sorted_bytes
#print axioms Paper7.NormalBarrier.SparseWalshCI.SignedGroup.encoded_volume

