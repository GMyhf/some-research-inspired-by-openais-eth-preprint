import Paper7.CircuitOracleCompactEmitter
import Paper7.CircuitOracleCompactFilteredField
import Paper7.CircuitOracleCompactFilteredStream

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open CompactWords CompactMemory Gates Counter.MarkScan

theorem slice_tail (xs : List Entry) (p B : ℕ) (hp:p<xs.length) (bw:0<B):
    slice xs p B=xs[p].2::((xs.drop (p+1)).take (B-1)).map Prod.snd:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bw.ne'
  rw [CompactWords.slice,←List.getElem_cons_drop hp,List.take_succ_cons,List.map_cons];rfl
theorem payload (c : Circuit w) (W p : ℕ) (pos:0<W) (fit:CircuitEncoding.Code.width (names c).length c.gates≤W):
    let B:=CircuitEncoding.Code.width w c.gates;let D:=names c;let b:=CircuitEncoding.Code.width D.length c.gates
    (List.range W).filterMap (record c W (p+4))=byteAt B b D (entries c) (3*B+1) p:=by
  let B:=CircuitEncoding.Code.width w c.gates
  let D:=names c
  let b:=CircuitEncoding.Code.width D.length c.gates
  let xs:=entries c
  let raw:=memory xs
  let a:=CompactWords.num raw p B
  let rel:=CompactFile.rename D a
  have form(j : ℕ):record c W (p+4) j=
      if hp:p<xs.length then if 3*B+1≤p then observed b xs[p] j (W-1-j) rel else none else none:=by
    simp only [record,show p+4≠0 by omega,show p+4≠1 by omega,show p+4≠2 by omega,show p+4≠3 by omega,if_false,Nat.add_sub_cancel];rfl
  change (List.range W).filterMap (record c W (p+4))=byteAt B b D xs (3*B+1) p
  rw [funext form,byteAt]
  by_cases hp:p<xs.length
  · simp only [dif_pos hp]
    by_cases good:3*B+1≤p
    · simp only [if_pos good]
      cases kind:xs[p].1 with
      | literal=>
        simpa only [observed,kind,cellBytes] using single W xs[p].2 pos
      | rest=>simp [observed,kind,cellBytes]
      | dummy=>
        have z:=field W b 0 fit (Nat.two_pow_pos _)
        simpa only [observed,kind,cellBytes,Nat.zero_testBit] using z
      | live=>
        have ptr_:liveEntry xs[p]=true:=by change (xs[p].1==Mark.live)=true;rw [kind];rfl
        have livep:live raw p=true:=((position xs p hp).1).trans ptr_
        have cap_:rel<2^b:=new_fits D c.gates a (CompactFile.actual c ⟨p,hp⟩ livep)
        have num_:Preparation.Bounded.value (xs[p].2::((xs.drop (p+1)).take (B-1)).map Prod.snd) 0=a:=by
          rw [←slice_tail xs p B hp (Nat.succ_pos _)];exact word c ⟨p,hp⟩ ptr_
        simp only [observed,kind,cellBytes,num_]
        exact field W b rel fit cap_
    · simp [good]
  · simp [hp]

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.payload



