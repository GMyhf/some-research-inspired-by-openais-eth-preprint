import Paper7.CircuitOracleCompactPhysicalRanks
import Paper7.CircuitOracleCompactOriginalNames

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Gates Counter.MarkScan

def positions (m : ℤ→Bool) (B N : ℕ):=(List.range N).filter (flag m B)
theorem member (m : ℤ→Bool) (B N p : ℕ):p∈positions m B N↔p<N ∧ Fresh m B p:=by
  simp only [positions,List.mem_filter,List.mem_range,flag_iff]
theorem size (m : ℤ→Bool) (B N : ℕ):(positions m B N).length=CompactRank.count (flag m B) N:=by
  induction N with
  | zero=>rfl
  | succ n ih=>
    rw [positions,List.range_succ,List.filter_append,List.length_append]
    change (positions m B n).length+([n].filter (flag m B)).length=_
    rw [ih,CompactRank.count];cases h:flag m B n <;>simp [h]

theorem find_first (m : ℤ→Bool) (B p : ℕ) (live_:live m p=true) (primary:num m p B<num m (B+1) B):
    ∃j≤p,Fresh m B j ∧ digits m j B=digits m p B:=by
  classical
  let P:=fun j=>live m j=true ∧ digits m j B=digits m p B
  have exists_:∃j,P j:=⟨p,live_,rfl⟩
  let j:=Nat.find exists_
  obtain ⟨livej,eq⟩:=Nat.find_spec exists_
  have first:∀i<j,¬P i:=fun i hi=>Nat.find_min exists_ hi
  have val_:num m j B=num m p B:=congrArg FiniteThreshold.number eq
  refine ⟨j,Nat.find_min' exists_ ⟨live_,rfl⟩,⟨livej,val_ ▸ primary,?_⟩,eq⟩
  intro i hi li same
  exact first i hi ⟨li,same.trans eq⟩

theorem distinct (m : ℤ→Bool) (B j i : ℕ) (jgood:Fresh m B j) (igood:Fresh m B i)
    (same:num m j B=num m i B):j=i:=by
  have eq:=FiniteThreshold.number_injective B same
  by_contra bad
  rcases lt_or_gt_of_ne bad with lt|gt
  · exact igood.2.2 j lt jgood.1 eq
  · exact jgood.2.2 i gt igood.1 eq.symm

theorem used (C : Circuit w) (i : Fin w):
    let B:=CircuitEncoding.Code.width w C.gates;let xs:=entries C;let m:=memory xs
    i∈Coordinates.dict C↔∃p∈positions m B xs.length,num m p B=i.val:=by
  let B:=CircuitEncoding.Code.width w C.gates
  let xs:=entries C
  let m:=memory xs
  have width:num m (B+1) B=w:=header_value C
  have cap:w<2^B:=by have h:=CircuitEncoding.Code.room w C.gates;unfold B;omega
  have numeral:FiniteThreshold.number (FiniteThreshold.digits B i.val)=i.val:=FiniteThreshold.number_digits B _ (i.isLt.trans cap)
  have cell (p : Fin xs.length) (live_:live m p.val=true):
      List.ofFn (digits m p.val B)=slice xs p.val B:=window_field C p ((position xs p.val p.isLt).1 ▸ live_)
  change i∈Coordinates.dict C↔_
  have original:CircuitEncoding.Code.field B i.val∈gather B xs↔i∈Coordinates.dict C:=CompactFile.original C i
  rw [←original,occurrence B (Nat.succ_pos _) xs]
  constructor
  · rintro ⟨p,live_,file⟩
    have livep:live m p.val=true:=((position xs p.val p.isLt).1).trans live_
    have eq:digits m p.val B=FiniteThreshold.digits B i.val:=List.ofFn_inj.mp ((cell p livep).trans file)
    have valp:num m p.val B=i.val:=(congrArg FiniteThreshold.number eq).trans numeral
    obtain ⟨q,within,first,match_⟩:=find_first m B p.val livep (by rw [width,valp];exact i.isLt)
    exact ⟨q,(member ..).mpr ⟨within.trans_lt p.isLt,first⟩,(congrArg FiniteThreshold.number match_).trans valp⟩
  · rintro ⟨q,found,eq⟩
    obtain ⟨lt,first⟩:=(member ..).mp found
    let p:Fin xs.length:=⟨q,lt⟩
    have bits:digits m q B=FiniteThreshold.digits B i.val:=FiniteThreshold.number_injective B (eq.trans numeral.symm)
    exact ⟨p,((position xs q lt).1).symm.trans first.1,(cell p first.1).symm.trans (congrArg List.ofFn bits)⟩

end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.used

