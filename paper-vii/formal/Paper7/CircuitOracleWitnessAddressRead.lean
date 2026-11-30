import Paper7.CircuitOracleWitnessAddressShape
import Paper7.CircuitLanguageResidueHeaders

namespace Paper7.CircuitLanguages.Relativized.WitnessShape
open WordSimulation.MultiTape Gates Preparation.ResidueHeaders WitnessSearch

theorem digit (xs : Word) (i : ℕ):Streaming.sym false xs i=(xs[i]?).getD false:=by simp [Streaming.sym]
theorem header_key (pre tail : Word) (n : ℕ):Header (Streaming.sym false (pre++(Fields.unary n++tail))) pre.length n:=by
  rw [spec]
  have at_ (j : ℕ):Streaming.sym false (pre++(Fields.unary n++tail)) (pre.length+j:ℕ)=((Fields.unary n++tail)[j]?).getD false:=by
    rw [digit,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  constructor
  · intro i h;rw [at_,Fields.unary,List.append_assoc,List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [at_,Fields.unary,List.append_assoc,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self]
    rfl

theorem unique {m : ℤ→Bool} {a n b : ℕ} (h:Header m a n) (j:Header m a b):n=b:=by
  rw [spec] at h j
  by_contra ne;rcases lt_or_gt_of_ne ne with l|l
  · exact Bool.noConfusion (h.2.symm.trans (j.1 n l))
  · exact Bool.noConfusion (j.2.symm.trans (h.1 b l))

theorem headings (e : ℕ→ℕ) (c : Circuit w) (s : Word):
    let m:=Streaming.sym false (WitnessSearch.address e c s)
    Header m 1 (size_ c) ∧ Header m (size_ c+3) (wide c):=by
  rw [actual]
  let W:=switches c s++suffix_ e c
  let a:Word:=[true]++Fields.unary (size_ c)++[false]
  let b:=CircuitEncoding.Code.field (wide c) w++CircuitEncoding.Code.field (wide c) (w+2*c.gates+2)
  have n:a.length=size_ c+3:=by simp [a,Fields.unary]
  have h:=header_key [true] ([false]++(Counter.MarkScan.header (wide c) w (w+2*c.gates+2)++W)) (size_ c)
  have k:=header_key a (b++W) (wide c)
  rw [n] at k
  exact ⟨by simpa only [preamble,W,List.append_assoc] using h,by simpa only [preamble,Counter.MarkScan.header,a,b,W,List.append_assoc] using k⟩

theorem flat_at {α β : Type} (xs : List α) (f : α→List β) (R : ℕ) (same:∀a∈xs,(f a).length=R)
    (r j : ℕ) (hr:r<xs.length) (hj:j<R):(xs.flatMap f)[r*R+j]?=(f xs[r])[j]?:=by
  induction xs generalizing r with
  | nil=>simp at hr
  | cons a xs ih=>
    rw [List.flatMap_cons]
    cases r with
    | zero=>simpa only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero] using
        List.getElem?_append_left (l₁:=f a) (l₂:=xs.flatMap f) (show j<(f a).length from (same a (List.mem_cons_self ..)) ▸ hj)
    | succ r=>
      have bound:r<xs.length:=Nat.lt_of_succ_lt_succ hr
      have eq:((r+1)*R+j)-(f a).length=r*R+j:=by rw [same a (List.mem_cons_self ..),Nat.succ_mul];omega
      rw [List.getElem?_append_right (by rw [same a (List.mem_cons_self ..),Nat.succ_mul];omega),eq,ih (fun i hi=>same i (List.mem_cons_of_mem _ hi)) _ bound]
      rfl

theorem tags (e : ℕ→ℕ) (c : Circuit w) (s : Word):
    let m:=Streaming.sym false (WitnessSearch.address e c s);let b:=(preamble c).length;let R:=span c
    (∀j<w,m (b+j*R+1:ℕ)=true) ∧ m (b+w*R+1:ℕ)=false:=by
  dsimp only
  let xs:=switches c s
  let end_:=suffix_ e c
  have len:xs.length=w*span c:=switch_length ..
  have slice (j : ℕ):Streaming.sym false (WitnessSearch.address e c s) ((preamble c).length+j:ℕ)=((xs++end_)[j]?).getD false:=by
    rw [actual,digit,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  constructor
  · intro j hj
    rw [Nat.add_assoc,slice,List.getElem?_append_left (by
      have h:=Nat.mul_le_mul_right (span c) (show j+1≤w by omega);rw [Nat.succ_mul] at h
      have hr:1<span c:=by dsimp [span];omega
      omega)]
    change (((List.finRange w).flatMap (fun i=>record_ c i (controls s i)))[j*span c+1]?).getD false=true
    rw [flat_at (List.finRange w) (fun i=>record_ c i (controls s i)) (span c) (fun i _=>test_size ..) j 1 (by simpa using hj) (by dsimp [span];omega)]
    rfl
  · rw [Nat.add_assoc,slice,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
    change ((suffix_ e c)[1]?).getD false=false
    simp only [suffix_,middle,List.replicate_succ,List.flatten_cons,List.append_assoc,copyBytes]
    rfl

end Paper7.CircuitLanguages.Relativized.WitnessShape
#print axioms Paper7.CircuitLanguages.Relativized.WitnessShape.tags
