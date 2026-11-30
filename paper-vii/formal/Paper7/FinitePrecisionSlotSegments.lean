import Paper7.FinitePrecisionOrdinaryMenu

/-! Four consecutive physical slots of a full packet and the swap of
the zero-coordinate base symbols used by every ordinary filler. -/

namespace Paper7.ExposureSeats

open ModeLabels SourceSeats Finset
open scoped BigOperators

variable {k r b:ℕ}
abbrev Segment (k r b:ℕ):=Page (k+2) r b × Slot k

def pos (j:Slot k) (v:Fin 4) : Slot (k+2) :=
  ⟨4*j.val+v.val,by have hj:=j.isLt;have hv:=v.isLt;rw [pow_add];norm_num;omega⟩

def seat (w:Segment k r b) (v:Fin 4) : Seat (k+2) r b := (w.1,pos w.2 v)

def splitPosition (k:ℕ) : Slot k×Fin 4 ≃ Slot (k+2) where
  toFun z:=pos z.1 z.2
  invFun x:=(⟨x.val/4,by apply (Nat.div_lt_iff_lt_mul (by decide)).mpr;simpa only [pow_add,show 2^2=4 by decide] using x.isLt⟩,
    ⟨x.val%4,Nat.mod_lt _ (by decide)⟩)
  left_inv z:=by
    apply Prod.ext <;> apply Fin.ext
    · exact (Nat.mul_add_div (by decide:0<4) _ _).trans (by rw [Nat.div_eq_of_lt z.2.isLt,Nat.add_zero])
    · change (4*z.1.val+z.2.val)%4=z.2.val;simp [Nat.add_mod,Nat.mod_eq_of_lt z.2.isLt]
  right_inv x:=by apply Fin.ext;exact (Nat.div_add_mod x.val 4)

def splitSeat (k r b:ℕ) : (Segment k r b×Fin 4) ≃ Seat (k+2) r b :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (splitPosition k))

theorem digit_bit (i x:ℕ) : digit i x=x.testBit i := by
  rw [digit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_decide,pow_succ]
  calc
    _ ↔ 1≤x%(2^i*2)/2^i := by rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),one_mul]
    _ ↔ _ := by rw [Nat.mod_mul_right_div_self];have bound:=Nat.mod_lt (x/2^i) (by decide:0<2);omega

theorem higher_bit (j:Slot k) (x y:Fin 4) {i:ℕ} (high:2≤ i) :
    digit i (pos j x).val=digit i (pos j y).val := by
  simp only [digit_bit,pos]
  change (2^2*j.val+x.val).testBit i=(2^2*j.val+y.val).testBit i
  rw [Nat.testBit_two_pow_mul_add _ (show x.val<2^2 from x.isLt),
    Nat.testBit_two_pow_mul_add _ (show y.val<2^2 from y.isLt),if_neg (by omega),if_neg (by omega)]

def Core (z:Cell (k+2) r) := ∀i:Fin (k+2),i.val<2→z.1 i=z.2 i

theorem turn_core (j:Slot k) (p:Cell (k+2) r) (x:Fin 4) : Core (turn (pos j x) p) ↔ Core p := by
  have hbit (i:Fin (k+2)) : (turn (pos j x) p).1 i=(turn (pos j x) p).2 i ↔ p.1 i=p.2 i := by
    cases z:digit i.val (pos j x).val <;> simp only [turn,z,↓reduceIte,Bool.false_eq_true]
    exact eq_comm
  exact ⟨fun h i hi=>(hbit i).mp (h i hi),fun h i hi=>(hbit i).mpr (h i hi)⟩

theorem segment_cell (w:Segment k r b) (core:Core (cell (seat w 0))) (x:Fin 4) :
    cell (seat w x)=cell (seat w 0) := by
  have h:Core w.1.1:=(turn_core _ _ _).mp core
  apply Prod.ext <;> funext i <;> by_cases lo:i.val<2
  · simp [seat,cell,turn,h i lo]
  · simp only [seat,cell,turn,higher_bit w.2 x 0 (show 2≤ i.val by omega)]
  · simp [seat,cell,turn,h i lo]
  · simp only [seat,cell,turn,higher_bit w.2 x 0 (show 2≤ i.val by omega)]

def swapZero (z:Cell (k+2) r) : Cell (k+2) r:=
  (fun i=>if i=0 then z.2 i else z.1 i,fun i=>if i=0 then z.1 i else z.2 i)

@[simp] theorem swap_twice (z:Cell (k+2) r) : swapZero (swapZero z)=z := by
  apply Prod.ext <;> funext i <;> by_cases e:i=0 <;> simp [swapZero,e]

theorem swap_fixed (z:Cell (k+2) r) (h:Core z) : swapZero z=z := by
  apply Prod.ext <;> funext i <;> by_cases e:i=0
  · subst i
    simpa only [swapZero,if_pos rfl] using (h 0 (show (0:ℕ)<2 by decide)).symm
  · simp [swapZero,e]
  · subst i
    simpa only [swapZero,if_pos rfl] using h 0 (show (0:ℕ)<2 by decide)
  · simp [swapZero,e]

def swapSeg (w:Segment k r b):Segment k r b:=((swapZero w.1.1,w.1.2),w.2)

@[simp] theorem swapSeg_twice (w:Segment k r b) : swapSeg (swapSeg w)=w := by simp [swapSeg]

theorem swapSeg_core (w:Segment k r b) (h:Core (cell (seat w 0))) : swapSeg w=w := by
  have eq:=swap_fixed w.1.1 ((turn_core _ _ _).mp h)
  simp [swapSeg,eq]

def evenOffset (j:Fin 2):Fin 4:=⟨2*j.val,by have:=j.isLt;omega⟩
def oddOffset (j:Fin 2):Fin 4:=⟨2*j.val+1,by have:=j.isLt;omega⟩

theorem pair_col_word (w:Segment k r b) (j:Fin 2) :
    (cell (seat (swapSeg w) (oddOffset j))).2=(cell (seat w (evenOffset j))).2 := by
  funext i
  by_cases h:i=0
  · subst i
    have even : digit 0 (pos w.2 (evenOffset j)).val=false:=by simp only [digit,pos,evenOffset,pow_zero,decide_eq_false_iff_not];omega
    have odd : digit 0 (pos w.2 (oddOffset j)).val=true:=by simp only [digit,pos,oddOffset,pow_zero,decide_eq_true_eq];omega
    simp [seat,cell,turn,swapSeg,swapZero,even,odd]
  · have same : digit i.val (pos w.2 (oddOffset j)).val=digit i.val (pos w.2 (evenOffset j)).val := by
      simp only [digit_bit,pos,oddOffset,evenOffset]
      obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (show i.val≠0 from fun z=>h (Fin.ext z))
      rw [hm,Nat.testBit_succ,Nat.testBit_succ]
      congr 1;omega
    simp [seat,cell,turn,swapSeg,swapZero,h,same]

#print axioms segment_cell
#print axioms pair_col_word

end Paper7.ExposureSeats
