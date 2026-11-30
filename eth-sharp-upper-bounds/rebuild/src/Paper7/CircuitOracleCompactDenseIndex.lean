import Paper7.CircuitOracleCompactDenseNames

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Gates Counter.MarkScan

theorem prefix_pos (m : ℤ→Bool) (B N p : ℕ) (mem:p∈positions m B N):
    ∃h:CompactRank.count (flag m B) p<(positions m B N).length,(positions m B N)[CompactRank.count (flag m B) p]=p:=by
  let f:=flag m B
  change ∃h:CompactRank.count f p<(positions m B N).length,(positions m B N)[CompactRank.count f p]=p
  induction N with
  | zero=>have h:=((member ..).mp mem).1;omega
  | succ n ih=>
    have all:positions m B (n+1)=positions m B n++[n].filter f:=by simp only [positions,List.range_succ,List.filter_append];rfl
    obtain ⟨lt,fp⟩:=(member ..).mp mem
    by_cases eq:p=n
    · subst p
      have fn:f n=true:=(flag_iff ..).mpr fp
      have one:positions m B (n+1)=positions m B n++[n]:=by simp [all,fn]
      have sz:(positions m B n).length=CompactRank.count f n:=size ..
      simp only [one,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,←sz]
      exact ⟨by omega,by simp⟩
    · have past:p∈positions m B n:=(member ..).mpr ⟨by omega,fp⟩
      obtain ⟨hi,read_⟩:=ih past
      have h:CompactRank.count f p<(positions m B (n+1)).length:=by rw [all,List.length_append];omega
      exact ⟨h,by simpa only [all,List.getElem_append_left hi] using read_⟩

theorem dense_index (C : Circuit w) (p : {j // j∈reps C}):
    (names C).idxOf (originalName C p)=CompactRank.count (flag (memory (entries C)) (CircuitEncoding.Code.width w C.gates)) p.val:=by
  obtain ⟨h,cell⟩:=prefix_pos _ _ _ _ p.property
  let idx:=CompactRank.count (flag (memory (entries C)) (CircuitEncoding.Code.width w C.gates)) p.val
  have h':idx<(reps C).length:=h
  have k:idx<(names C).length:=by simpa only [names,List.length_map,List.length_attach] using h'
  let i:Fin (names C).length:=⟨idx,k⟩
  have same:(names C).get i=originalName C p:=by
    change ((reps C).attach.map (originalName C))[idx]=_
    rw [List.getElem_map];apply congrArg (originalName C);apply Subtype.ext
    simpa only [List.getElem_attach] using cell
  have unique:=CircuitEncoding.address_get (names C) (nodup C) i
  have digit:=congrArg Fin.val unique
  change (names C).idxOf ((names C).get i)=idx at digit
  rwa [same] at digit

end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.dense_index


