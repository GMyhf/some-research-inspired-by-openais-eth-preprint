import Paper7.WordMemoryPublicEventGeometry
import Paper7.WordMemoryPublicExchangeMeaning

/-! Each record block updates the same actual word slice as its decoded
event, emits exactly its original gate witnesses and protects the prefix. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events
open MultiTape Bitonic PublicTrace

theorem step_meaning (w base cap T : ℕ) (room:base+cap*w ≤ T) (e : Event) (legal:Legal cap e)
    (x : ℕ → Fin (2^w)) (m : ℤ → Bool) (stored:Stored w base cap m x):
    let A:=result (number ![w,base,T] e) m
    A.2=gatesAt e x ∧ Stored w base cap A.1 (e.apply x) ∧ ∀z:ℕ,z<base → A.1 z=m z:=by
  cases e with
  | exchange a b=>
    obtain ⟨ha,hb,ne⟩:=legal
    have left_:=le_trans (ordered_slots base w a cap ha) room
    have right_:=le_trans (ordered_slots base w b cap hb) room
    obtain ⟨bits_,low,high,kept⟩:=exchange_meaning w (slot base w a) (slot base w b) T m (x a) (x b)
      left_ right_ (distinct_slot base w a b ne) (stored a ha) (stored b hb)
    refine ⟨bits_,?_,?_⟩
    · intro i inside j
      by_cases ea:i=a
      · subst i;simpa only [Event.apply,if_true] using low j
      · by_cases eb:i=b
        · subst i;simpa only [Event.apply,if_neg ea,if_true] using high j
        · rw [Event.apply,if_neg ea,if_neg eb]
          exact (kept _ (slot_inside w base cap T i room inside j) (slot_apart base w i a ea j) (slot_apart base w i b eb j)).trans (stored i inside j)
    · intro z before
      exact kept z (by omega) (Or.inl (by unfold slot;omega)) (Or.inl (by unfold slot;omega))
  | reverse a h=>
    change a+h ≤ cap at legal
    have fit:=Nat.mul_le_mul_right w legal
    rw [Nat.add_mul] at fit
    have apart:slot base w a+h*w ≤ T:=by unfold slot;omega
    obtain ⟨none_,copied,kept⟩:=reversal w h (slot base w a) T m apart
    refine ⟨none_,?_,?_⟩
    · intro i inside j
      by_cases in_:a ≤ i ∧ i<a+h
      · let t:=i-a
        have local_:t<h:=by dsimp [t];omega
        have pos:a+t=i:=by dsimp [t];omega
        have dst:slot (slot base w a) w t=slot base w i:=by rw [slot_comp,pos]
        have src:a+(h-1-t)<cap:=by omega
        have hbit:=copied t local_ j;rw [dst,slot_comp,stored _ src] at hbit
        simpa only [Event.apply,if_pos in_] using hbit
      · rw [Event.apply,if_neg in_]
        exact (kept _ (slot_inside w base cap T i room inside j) (outside_slice base w i a h in_ j)).trans (stored i inside j)
    · intro z before;exact kept _ (by omega) (Or.inl (by unfold slot;omega))

theorem full_trace (w base cap T : ℕ) (room:base+cap*w ≤ T) (events : List Event)
    (legal:∀e∈events,Legal cap e) (x : ℕ → Fin (2^w)) (m : ℤ → Bool) (stored:Stored w base cap m x):
    let A:=result (events.flatMap (number ![w,base,T])) m
    A.2=witness events x ∧ Stored w base cap A.1 (PublicTrace.execute events x) ∧ ∀z:ℕ,z<base → A.1 z=m z:=by
  induction events generalizing x m with
  | nil=>exact ⟨rfl,stored,fun _ _=>rfl⟩
  | cons e es ih=>
    let L:=result (number ![w,base,T] e) m
    obtain ⟨here,next,old⟩:=step_meaning w base cap T room e (legal _ List.mem_cons_self) x m stored
    obtain ⟨tail,final_,kept⟩:=ih (fun f h=>legal f (List.mem_cons_of_mem _ h)) (e.apply x) L.1 next
    rw [List.flatMap_cons,joined]
    exact ⟨congrArg₂ List.append here tail,final_,fun z h=>(kept z h).trans (old z h)⟩

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Events.full_trace
