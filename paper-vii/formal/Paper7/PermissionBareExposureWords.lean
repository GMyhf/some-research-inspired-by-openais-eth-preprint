import Paper7.DNNFExplicitNativeFullSeats

/-! Exact changes of the whole two ownership words inside each
four-slot packet segment. A paired odd endpoint exchanges the two
raw zero-coordinate symbols, so both ends retain the same entire
ordered label pair after turning the packet. -/
namespace Paper7.PermissionBareExposureWords
open ExposureSeats SourceSeats ModeLabels

theorem delta (j:Slot k) (o:Fin 4) (i:Fin (k+2)):
    digit i.val (pos j o).val=Bool.xor (digit i.val o.val) (digit i.val (pos j 0).val):=by
  simp only [digit_bit,pos]
  change (2^2*j.val+o.val).testBit i.val=Bool.xor (o.val.testBit i.val) ((2^2*j.val+0).testBit i.val)
  rw [Nat.testBit_two_pow_mul_add _ (show o.val<2^2 from o.isLt),Nat.testBit_two_pow_mul_add _ (by decide:0<2^2)]
  by_cases lo:i.val<2
  · rw [if_pos lo,if_pos lo,Nat.zero_testBit,Bool.xor_false]
  · have hi:2 ≤ i.val:=by omega
    have p:2^2≤2^i.val:=Nat.pow_le_pow_right (by decide) hi
    have small:o.val<2^i.val:=o.isLt.trans_le p
    rw [if_neg lo,if_neg lo,Nat.testBit_lt_two_pow small,Bool.false_xor]

def mask (k:ℕ) (o:Fin 4):Slot (k+2):=⟨o.val,o.isLt.trans_le (Nat.pow_le_pow_right (by decide:0<2) (by omega:2≤k+2))⟩

theorem inside (u:Segment k r b) (o:Fin 4):
    cell (seat u o)=turn (mask k o) (cell (seat u 0)):=by
  apply Prod.ext <;>funext i <;>
    simp only [cell,seat,turn,mask,delta u.2 o i] <;>
    cases digit i.val o.val <;>cases digit i.val (pos u.2 0).val <;>rfl

theorem pair_row (w:Segment k r b) (j:Fin 2):
    (cell (seat (swapSeg w) (oddOffset j))).1=(cell (seat w (evenOffset j))).1:=by
  funext i;by_cases h:i=0
  · subst i
    have even:digit 0 (pos w.2 (evenOffset j)).val=false:=by simp only [digit,pos,evenOffset,pow_zero,decide_eq_false_iff_not];omega
    have odd:digit 0 (pos w.2 (oddOffset j)).val=true:=by simp only [digit,pos,oddOffset,pow_zero,decide_eq_true_eq];omega
    simp [seat,cell,turn,swapSeg,swapZero,even,odd]
  · have same:digit i.val (pos w.2 (oddOffset j)).val=digit i.val (pos w.2 (evenOffset j)).val:=by
      simp only [digit_bit,pos,oddOffset,evenOffset]
      obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (show i.val≠0 from fun z=>h (Fin.ext z))
      rw [hm,Nat.testBit_succ,Nat.testBit_succ];congr 1;omega
    simp [seat,cell,turn,swapSeg,swapZero,h,same]

theorem pair_words (w:Segment k r b) (j:Fin 2):
    cell (seat (swapSeg w) (oddOffset j))=cell (seat w (evenOffset j)):=
  Prod.ext (pair_row w j) (pair_col_word w j)

end Paper7.PermissionBareExposureWords
#print axioms Paper7.PermissionBareExposureWords.inside
#print axioms Paper7.PermissionBareExposureWords.pair_words
