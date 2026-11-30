import Paper7.CircuitOracleCompactMarkedRead

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open Counter.MarkScan Gates

def slice (xs : List Entry) (p B : ℕ):=((xs.drop p).take B).map Prod.snd
theorem occurrence (B : ℕ) (pos:0<B) (xs : List Entry) (z : Word):
    z∈gather B xs↔∃p : Fin xs.length,liveEntry xs[p.val]=true ∧ slice xs p.val B=z:=by
  induction xs with
  | nil=>exact ⟨fun h=>False.elim (List.not_mem_nil h),fun h=>Fin.elim0 h.choose⟩
  | cons e xs ih=>
    cases e with | mk m b=>
      have front:slice ((m,b)::xs) 0 B=b::(xs.take (B-1)).map Prod.snd:=by
        obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
        simp [slice]
      have rest (p : Fin xs.length):slice ((m,b)::xs) p.succ.val B=slice xs p.val B:=rfl
      constructor
      · intro hz
        by_cases h:m=.live
        · rw [gather,if_pos h,List.mem_cons] at hz
          rcases hz with rfl|in_
          · exact ⟨⟨0,Nat.succ_pos _⟩,by simpa only [List.getElem_cons_zero,liveEntry,beq_iff_eq] using h,front⟩
          · obtain ⟨p,a,t⟩:=ih.mp in_;exact ⟨p.succ,a,(rest p).trans t⟩
        · rw [gather,if_neg h] at hz;obtain ⟨p,a,t⟩:=ih.mp hz;exact ⟨p.succ,a,(rest p).trans t⟩
      · rintro ⟨p,live_,eq⟩
        cases p using Fin.cases with
        | zero=>
          have good:m=.live:=by simpa [liveEntry] using live_
          rw [gather,if_pos good,List.mem_cons];exact Or.inl (eq.symm.trans front)
        | succ p=>
          have fromRest:=ih.mpr ⟨p,live_,(rest p).symm.trans eq⟩
          by_cases good:m=.live <;>simp [gather,good,fromRest]

theorem pointer_size (B : ℕ) (xs : List CompactFile.Token) (well:∀t∈xs,Well B t) (z : Word) (hz:z∈xs.filterMap CompactFile.Token.field):z.length=B:=by
  obtain ⟨t,mem,eq⟩:=List.mem_filterMap.mp hz
  have ok:=well t mem
  cases t <;>simp_all [CompactFile.Token.field,Well]
theorem full_field (C : Circuit w) (p : Fin (entries C).length) (pointer:liveEntry (entries C)[p.val]=true):
    p.val+CircuitEncoding.Code.width w C.gates≤(entries C).length:=by
  let B:=CircuitEncoding.Code.width w C.gates
  let xs:=entries C
  let z:=slice xs p.val B
  have found:z∈gather B xs:=(occurrence B (Nat.succ_pos _) xs z).mpr ⟨p,pointer,rfl⟩
  rw [show gather B xs=_ from all_pointers C,List.mem_append,List.mem_singleton] at found
  have size:z.length=B:=found.elim (pointer_size B _ (proper B C.table) z) (fun h=>h ▸ CircuitEncoding.Code.field_length ..)
  change (((xs.drop p.val).take B).map Prod.snd).length=B at size
  simp only [List.length_map,List.length_take,List.length_drop] at size
  change p.val+B≤xs.length
  have h:p.val<xs.length:=p.isLt;omega

theorem window_field (C : Circuit w) (p : Fin (entries C).length) (ptr:liveEntry (entries C)[p.val]=true):
    let B:=CircuitEncoding.Code.width w C.gates;let xs:=entries C
    List.ofFn (digits (memory xs) p.val B)=slice xs p.val B:=window _ _ _ (full_field C p ptr)

theorem header_value (C : Circuit w):let B:=CircuitEncoding.Code.width w C.gates;let m:=memory (entries C)
    num m (B+1) B=w:=by
  let B:=CircuitEncoding.Code.width w C.gates
  let xs:=entries C
  let ww:=CircuitEncoding.Code.field B w
  let tail:=CircuitEncoding.Code.field B C.gates++(File.records B C.table++CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output))
  have bytes:xs.map Prod.snd=Fields.unary B++(ww++tail):=original_bytes C
  have h:(Fields.unary B).length=B+1:=by simp [Fields.unary]
  have scale_:ww.length=B:=CircuitEncoding.Code.field_length ..
  have room:B+1+B≤xs.length:=by have hh:=congrArg List.length bytes;simp only [List.length_map,List.length_append,h,scale_] at hh;omega
  have source:=window xs (B+1) B room
  have sub:((xs.drop (B+1)).take B).map Prod.snd=ww:=by
    rw [List.map_take,List.map_drop,bytes,←h,List.drop_left,←scale_,List.take_left]
  have recovered:digits (memory xs) (B+1) B=FiniteThreshold.digits B w:=List.ofFn_inj.mp (source.trans sub)
  change FiniteThreshold.number (digits (memory xs) (B+1) B)=w
  rw [recovered,FiniteThreshold.number_digits];have fit:=CircuitEncoding.Code.room w C.gates;unfold B;omega
end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.full_field
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.header_value

