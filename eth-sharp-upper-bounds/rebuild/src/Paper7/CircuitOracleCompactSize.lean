import Paper7.CircuitOracleCompactRewriteTable

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Gates Counter.MarkScan

theorem dense_width (c : Circuit w):(names c).length≤w:=by
  have size: (names c).toFinset.card≤Fintype.card (Fin w):=Finset.card_le_univ _
  simpa only [List.toFinset_card_of_nodup (nodup c),Fintype.card_fin] using size
theorem shortened (B b : ℕ) (D : List (Fin w)) (ls : List CompactFile.Token) (small:b≤B) (typed:∀t∈ls,Well B t):
    (ls.flatMap (CompactFile.rewrite b D)).length≤(ls.flatMap CompactFile.Token.bytes).length:=by
  induction ls with
  | nil=>rfl
  | cons t ls ih=>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    apply Nat.add_le_add _ (ih (fun s h=>typed s (List.mem_cons_of_mem _ h)))
    have type_:=typed t (List.mem_cons_self ..)
    cases t with
    | literal=>rfl
    | pointer z=>change z.length=B at type_;simpa only [CompactFile.rewrite,CompactFile.Token.bytes,CircuitEncoding.Code.field_length,type_] using small
    | unused z=>change z.length=B at type_;simpa only [CompactFile.rewrite,CompactFile.Token.bytes,CircuitEncoding.Code.field_length,type_] using small

theorem size_bound (c : Circuit w):(File.write (dense c)).length≤(File.write c).length:=by
  let B:=CircuitEncoding.Code.width w c.gates
  let D:=names c
  let b:=CircuitEncoding.Code.width D.length c.gates
  let ts:=(CompactFile.groups B c.table).flatten
  let ls:=ts++[CompactFile.ptr B c.output]
  have step_:D.length+c.gates+2≤w+c.gates+2:=Nat.add_le_add_right (Nat.add_le_add_right (dense_width c) _) _
  have small:b≤B:=Nat.succ_le_succ ((Nat.le_log2 (by omega:w+c.gates+2≠0)).mpr ((Nat.log2_self_le (by omega:D.length+c.gates+2≠0)).trans step_))
  have type_ (t : CompactFile.Token) (ht:t∈ls):Well B t:=by
    rcases List.mem_append.mp ht with before|after
    · exact proper B c.table t before
    · have eq:t=CompactFile.ptr B c.output:=List.mem_singleton.mp after
      rw [eq];exact CircuitEncoding.Code.field_length ..
  have body:=shortened B b D ls small type_
  have target:Counter.MarkScan.header b D.length c.gates++ls.flatMap (CompactFile.rewrite b D)=File.write (dense c):=CompactFile.complete c
  have orig:Counter.MarkScan.header B w c.gates++ls.flatMap CompactFile.Token.bytes=File.write c:=by
    simp only [ls,ts,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,CompactFile.table_bytes,
      CompactFile.ptr,CompactFile.Token.bytes,Counter.MarkScan.header,File.write,List.append_assoc,B]
  have head (a u : ℕ):(Counter.MarkScan.header a u c.gates).length=3*a+1:=by
    simp [Counter.MarkScan.header,Fields.unary,CircuitEncoding.Code.field_length];omega
  rw [←target,←orig,List.length_append,List.length_append,head,head];omega

end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.size_bound


