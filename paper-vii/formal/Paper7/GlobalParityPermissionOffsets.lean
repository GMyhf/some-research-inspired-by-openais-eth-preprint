import Paper7.GlobalParityPaddedFile

/-! Every live immutable permission has a public numerical address in the
physical sign file. The first positive copy reads the old or forced arc;
all of the remaining copies and the negative permission are open. -/
namespace Paper7.GlobalParityPermissionOffsets
open GlobalParityPermissionBits GlobalParityPaddedFile GlobalParityPrintedPadding GlobalParityPaddedCount
open PermanentEncoding HCSwitch HCPermissions OrdinaryPermissions
open scoped Classical
theorem grouped {A:Type} (g:ℕ→List A) (w:ℕ) (sz:∀i,(g i).length=w) (n:ℕ):
    ((List.range n).flatMap g).length=n*w:=by
  induction n with | zero=>simp | succ n ih=>rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,ih,sz,Nat.succ_mul]
theorem entry {A:Type} (g:ℕ→List A) (w:ℕ) (sz:∀i,(g i).length=w) (n i j:ℕ) (hi:i<n) (hj:j<w):
    ((List.range n).flatMap g)[i*w+j]?=(g i)[j]?:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases end_:i=n
    · subst i;rw [List.getElem?_append_right (by rw [grouped g w sz n];omega),grouped g w sz n,Nat.add_sub_cancel_left]
    · have lt:i<n:=by omega
      have u:(i+1)*w≤n*w:=Nat.mul_le_mul_right w lt
      rw [Nat.succ_mul] at u
      rw [List.getElem?_append_left (by rw [grouped g w sz n];omega)];exact ih lt
theorem segment_len (K:ℕ) (pos:0<K) (b:Bool):(segment K b).length=K+1:=by simp [GlobalParityPermissionBits.segment];omega
theorem read_ (P K:ℕ) (pos:0<K) (G:ℕ→ℕ→Bool) (i j k:ℕ) (hi:i<P) (hj:j<P) (hk:k<K+1):
    (word P K G)[(i*P+j)*(K+1)+k]?=(segment K (G i j))[k]?:=by
  let l:=K+1;let row:=fun i=>(List.range P).flatMap (fun j=>segment K (G i j))
  have sz:∀i,(row i).length=P*l:=fun i=>grouped _ l (fun _=>segment_len K pos _) P
  have inside:j*l+k<P*l:=by have z:=Nat.mul_le_mul_right l hj;rw [Nat.succ_mul] at z;omega
  have eq:(i*P+j)*l+k=i*(P*l)+(j*l+k):=by ring
  change ((List.range P).flatMap row)[(i*P+j)*l+k]?=_
  rw [eq,entry row (P*l) sz P i (j*l+k) hi inside]
  exact entry _ l (fun _=>segment_len K pos _) P j k hj hk
def offset {D K:ℕ} (pin:P (K:=K) (loopless D)):ℕ:=
  let e:=arc pin;let side:=pin.elim (fun _=>0) (fun z=>z.2.val+1)
  (e.val.1.val*D+e.val.2.val)*(K+1)+side
theorem actual (G:ℕ→ℕ→Bool) {D K:ℕ} (pos:0<K) (p:P (K:=K) (loopless D)):
    (word D K G)[offset p]?=some (bits (fun _=>true) (fun e j=>if j=(⟨0,pos⟩:Fin K) then G e.val.1.val e.val.2.val else true) p):=by
  rcases p with e|⟨e,c⟩
  · exact (read_ D K pos G e.val.1.val e.val.2.val 0 e.val.1.isLt e.val.2.isLt (by omega)).trans rfl
  · change (word D K G)[(e.val.1.val*D+e.val.2.val)*(K+1)+(c.val+1)]?=some (if c=⟨0,pos⟩ then G _ _ else true)
    rw [read_ _ _ pos _ _ _ _ e.val.1.isLt e.val.2.isLt (by omega)]
    by_cases z:c.val=0
    · rw [if_pos (Fin.ext z),z];rfl
    · rw [if_neg (fun k=>z (congrArg Fin.val k))]
      obtain ⟨j,jv⟩:=Nat.exists_eq_succ_of_ne_zero z
      rw [jv];change (List.replicate (K-1) true)[j]?=some true
      simp [show j<K-1 by omega]
#print axioms actual
end Paper7.GlobalParityPermissionOffsets
