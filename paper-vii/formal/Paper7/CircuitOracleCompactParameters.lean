import Paper7.CircuitOracleCompactDenseIndex
import Paper7.CircuitOracleCompactAutoRank
import Paper7.CircuitOracleCompactAddressTest

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Gates Counter.MarkScan

theorem numeric_field (xs : List Entry) (pre rest : Word) (B a : ℕ) (room:a<2^B)
    (file:xs.map Prod.snd=pre++(CircuitEncoding.Code.field B a++rest)):
    num (memory xs) pre.length B=a:=by
  let f:=CircuitEncoding.Code.field B a
  change _=pre++(f++rest) at file
  have size:f.length=B:=CircuitEncoding.Code.field_length ..
  have fits:pre.length+B≤xs.length:=by
    have len:=congrArg List.length file;simp only [List.length_map,List.length_append,size] at len;omega
  have raw:=window xs pre.length B fits
  have cell:((xs.drop pre.length).take B).map Prod.snd=f:=by
    rw [List.map_take,List.map_drop,file,List.drop_left,←size];exact List.take_left
  have bits:digits (memory xs) pre.length B=FiniteThreshold.digits B a:=List.ofFn_inj.mp (raw.trans cell)
  rw [num,bits,FiniteThreshold.number_digits _ _ room]

theorem gate_header (C : Circuit w):let B:=CircuitEncoding.Code.width w C.gates
    num (memory (entries C)) (B+1+B) B=C.gates:=by
  let B:=CircuitEncoding.Code.width w C.gates
  let p:=Fields.unary B++CircuitEncoding.Code.field B w
  let t:=File.records B C.table++CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output)
  have file:(entries C).map Prod.snd=p++(CircuitEncoding.Code.field B C.gates++t):=by
    simpa only [p,t,File.write,List.append_assoc] using original_bytes C
  have fit:C.gates<2^B:=by have lim:=CircuitEncoding.Code.room w C.gates;change _<2^(CircuitEncoding.Code.width w C.gates);omega
  have src:=numeric_field _ _ _ _ _ fit file
  have sz:p.length=B+1+B:=by simp [p,Fields.unary,CircuitEncoding.Code.field_length];omega
  rw [sz] at src;exact src

theorem tail_flags (C : Circuit w) (j : ℕ) (pos:(entries C).length≤j):
    flag (memory (entries C)) (CircuitEncoding.Code.width w C.gates) j=false:=by
  rw [←Bool.not_eq_true,flag_iff];intro h
  exact Bool.noConfusion ((absent (entries C) j pos).symm.trans h.1)

theorem total (C : Circuit w) (N : ℕ) (room:(entries C).length≤N):
    CompactRank.count (flag (memory (entries C)) (CircuitEncoding.Code.width w C.gates)) N=(names C).length:=by
  induction N with
  | zero=>have eq:(entries C).length=0:=by omega
          simpa only [eq] using (size_eq C).symm
  | succ N ih=>
    by_cases mx:(entries C).length≤N
    · rw [CompactRank.count,tail_flags C N mx,Bool.toNat_false,Nat.add_zero,ih mx]
    · have eq:(entries C).length=N+1:=by omega
      simpa only [eq] using (size_eq C).symm

end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.gate_header
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.total


