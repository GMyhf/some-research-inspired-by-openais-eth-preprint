import AffineTestSender
import NativeRankGuards

/-! One charged MSB-first long-division tick. The rank itself is always a
binary word; only its fixed bit width is supplied as a unary counter. -/
namespace SharpETH.GeneralSender.DivTick
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open Paper7.CircuitLanguages
open Paper7.ReductionLanguages (Decider)
open SharpETH.Compact.NativeRankGuards (Job step_printed sub_not_wrap)

structure Tick where
  w : Nat
  r : Word w
  d : Word (w+1)
  next : Bool
  small : r.val < d.val

def Tick.total (s : Tick) : Nat := 2*s.r.val+s.next.toNat
def Tick.request (s : Tick) : List Bool :=
  pair (tally s.w) (pair (s.next::encode s.w s.r) (encode (s.w+1) s.d))

def Tick.guard (s : Tick) : Job :=
  ⟨s.w+1,(s.total : Word (s.w+1)),s.d⟩

def Tick.reply (s : Tick) : List Bool :=
  pair [decide (s.d.val≤s.total)] (BitStream.low (s.w+1) (s.total%s.d.val) [])

theorem total_fits (s : Tick) : s.total < 2^(s.w+1) := by
  have h := s.r.val_lt
  rw [pow_succ]
  unfold Tick.total
  cases s.next <;> simp <;> omega

theorem total_value (s : Tick) : s.guard.x.val=s.total := by
  exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (total_fits s))

theorem add_bit (s : Tick) :
    encode (s.w+1) s.guard.x = s.next::encode s.w s.r := by
  rw [show s.guard.x = (s.total : Word (s.w+1)) from rfl,encode_cast,BitStream.low]
  unfold Tick.total encode
  have lo : (2*s.r.val+s.next.toNat)%2 = s.next.toNat := by cases s.next <;> simp
  have hi : (2*s.r.val+s.next.toNat)/2 = s.r.val := by
    cases s.next with
    | false => simp
    | true => simp; omega
  rw [lo,hi]
  cases s.next <;> simp

theorem prints_guard : Prints Tick.request (fun s=>s.guard.src) := by
  have a := copy Tick.request
  have w : Prints Tick.request (fun s=>tally (s.w+1)) :=
    (constant Tick.request [true]).append a.first
  apply (w.both a.second).congr
  intro s
  change pair (tally (s.w+1)) (pair (s.next::encode s.w s.r) (encode (s.w+1) s.d)) = _
  rw [←add_bit s]
  rfl

theorem rem_small (s : Tick) : s.total < 2*s.d.val := by
  have h := s.small
  unfold Tick.total
  cases s.next <;> simp <;> omega

theorem remainder (s : Tick) :
    (if s.guard.x.val < s.guard.y.val then encode s.guard.p s.guard.x else s.guard.sub) =
      BitStream.low (s.w+1) (s.total%s.d.val) [] := by
  have y : s.guard.y.val=s.d.val := rfl
  rw [total_value,y]
  by_cases h : s.total < s.d.val
  · simp only [h,if_true,Nat.mod_eq_of_lt h]
    change encode (s.w+1) (s.total : Word (s.w+1)) = _
    exact encode_cast _ _
  · simp only [h,if_false]
    have ge : s.d.val ≤ s.total := Nat.le_of_not_gt h
    have near : s.total-s.d.val < s.d.val := by have := rem_small s; omega
    have de : s.total%s.d.val=s.total-s.d.val := by
      rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt near]
    rw [de,sub_not_wrap s.guard (by rw [total_value,y]; exact ge),total_value,y]
    rfl

theorem prints_tick : Prints Tick.request Tick.reply := by
  have comp := prints_guard.then_ (step_printed.reindex Tick.guard)
  have l := comp.first
  have flipped := l.then_ (substitute (fun s : Tick=>s.guard.less) (fun t=>[!t]))
  apply (flipped.both comp.second).congr
  intro s
  change pair [!decide (s.guard.x.val<s.guard.y.val)]
    (if s.guard.x.val<s.guard.y.val then encode s.guard.p s.guard.x else s.guard.sub) = _
  rw [remainder s,total_value]
  change pair [!decide (s.total<s.d.val)] _ = _
  by_cases h : s.total<s.d.val
  · simp [Tick.reply,h,not_le_of_gt h]
  · simp [Tick.reply,h,Nat.le_of_not_gt h]

theorem returns_tick :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : Nat, ∀ s : Tick,
      ∃ t ≤ C*(s.request.length+1)^e,
        FileCall.Returns D o (Fields.word s.request) (Fields.word s.reply) t
          (C*(s.request.length+1)^e) := by
  obtain ⟨D,o,C,e,h⟩ := prints_tick.returns
  refine ⟨D,o,C,e,?_⟩
  intro s
  obtain ⟨t,ht,run_⟩ := h s
  exact ⟨t,ht,space_mono run_ ht⟩

#print axioms add_bit
#print axioms remainder
#print axioms prints_tick
#print axioms returns_tick
end SharpETH.GeneralSender.DivTick
