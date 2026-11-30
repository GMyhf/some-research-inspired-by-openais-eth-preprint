import Paper7.WordMemoryPublicEventWriter
import Paper7.WordMemoryPublicSortAuxiliary

/-! The concrete gate and copy instructions access bounded word
slices. Each original comparison uses two distinct actual word slots. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events
open MultiTape Bitonic PublicTrace

def Legal (cap : ℕ) : Event → Prop
  | .exchange a b=>a<cap ∧ b<cap ∧ a≠b
  | .reverse a h=>a+h ≤ cap

theorem trace_legal {k : ℕ} (P : Net k) (base cap : ℕ) (fit:base+slots k ≤ cap):
    ∀e∈trace P base,Legal cap e:=by
  induction P generalizing base with
  | id=>simp [trace]
  | seq a b pa pb=>
    intro e h;rcases List.mem_append.mp h with h|h
    · exact pa base fit _ h
    · exact pb base fit _ h
  | @half k a b pa pb=>
    intro e h;rcases List.mem_append.mp h with h|h
    · exact pa base (by change base+(slots k+slots k) ≤ cap at fit;omega) _ h
    · exact pb (base+slots k) (by change base+(slots k+slots k) ≤ cap at fit;omega) _ h
  | @cross k=>
    intro e h
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
    have small:=List.mem_range.mp hi
    change base+(slots k+slots k) ≤ cap at fit
    change base+i<cap ∧ base+slots k+i<cap ∧ base+i≠base+slots k+i
    omega
  | @reverseRight k=>
    intro e h;obtain rfl:=List.mem_singleton.mp h
    change base+(slots k+slots k) ≤ cap at fit
    change base+slots k+slots k ≤ cap;omega

def Stored (w base cap : ℕ) (m : ℤ → Bool) (x : ℕ → Fin (2^w)):Prop:=
  ∀i<cap,∀j:Fin w,m (slot base w i+j.val:ℕ)=bits (BitVec.ofFin (x i)) j

theorem slot_inside (w base cap T i : ℕ) (room:base+cap*w ≤ T) (hi:i<cap) (j : Fin w):
    slot base w i+j.val<T:=by have h:=ordered_slots base w i cap hi;unfold slot at *;have:=j.isLt;omega

theorem slot_apart (base w i a : ℕ) (h:i≠a) (j : Fin w):
    slot base w i+j.val<slot base w a ∨ slot base w a+w ≤ slot base w i+j.val:=by
  rcases distinct_slot base w i a h with lo|hi
  · exact Or.inl (by have:=j.isLt;omega)
  · exact Or.inr (by omega)

theorem slot_comp (base w a i : ℕ):slot (slot base w a) w i=slot base w (a+i):=by
  unfold slot;rw [Nat.add_mul,Nat.add_assoc]

theorem outside_slice (base w i a h : ℕ) (outside:¬(a ≤ i ∧ i<a+h)) (j : Fin w):
    slot base w i+j.val<slot base w a ∨ slot base w a+h*w ≤ slot base w i+j.val:=by
  by_cases low:i<a
  · have bound:=ordered_slots base w i a low;left;have:=j.isLt;omega
  · have bound:=Nat.mul_le_mul_right w (show a+h ≤ i by omega)
    rw [Nat.add_mul] at bound;right;unfold slot;omega

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events.trace_legal
