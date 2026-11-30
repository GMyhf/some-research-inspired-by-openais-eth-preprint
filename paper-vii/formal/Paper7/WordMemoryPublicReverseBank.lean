import Paper7.WordMemoryPublicWitnessSource
import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView

/-! A right-half reversal uses a separate contiguous scratch bank.
Its two physical copy passes preserve all earlier data outside the slice. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.Interpreter MultiTape.Flat
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def slot (base w i : ℕ):=base+i*w
theorem ordered_slots (base w i j : ℕ) (before:i<j):slot base w i+w ≤ slot base w j:=by
  have h:=Nat.mul_le_mul_right w (Nat.succ_le_of_lt before)
  rw [Nat.succ_mul] at h;unfold slot;omega
theorem distinct_slot (base w i j : ℕ) (ne:i≠j):
    slot base w i+w ≤ slot base w j ∨ slot base w j+w ≤ slot base w i:=by
  rcases Nat.lt_or_gt_of_ne ne with a|b
  · exact Or.inl (ordered_slots _ _ _ _ a)
  · exact Or.inr (ordered_slots _ _ _ _ b)

def savedRows (w h L T i : ℕ):=NativeBinary.copyRows w (slot L w (h-1-i)) (slot T w i)
def saved (w h L T k : ℕ):=(List.range k).flatMap (savedRows w h L T)
theorem copy_at (w a d : ℕ) (m : ℤ → Bool) (disj:a+w ≤ d ∨ d+w ≤ a) (j : Fin w):
    rows 0 m (NativeBinary.copyRows w a d) (d+j.val:ℕ)=m (a+j.val:ℕ):=by
  have h:=NativeBinary.copy_value w a d m disj
  rw [NativeBinary.view_ofFn m] at h
  exact NativeBinary.view_field _ d w _ h j

theorem saved_prefix (w h L T k : ℕ) (fit:k ≤ h) (apart:L+h*w ≤ T) (m : ℤ → Bool):
    let z:=rows 0 m (saved w h L T k)
    (∀i<k,∀j:Fin w,z (slot T w i+j.val:ℕ)=m (slot L w (h-1-i)+j.val:ℕ)) ∧ 
      ∀i:ℕ,i<T → z i=m i:=by
  induction k with
  | zero=>exact ⟨fun _ bad=>by omega,fun _ _=>rfl⟩
  | succ k ih=>
    let prev:=rows 0 m (saved w h L T k)
    obtain ⟨done,old⟩:=ih (by omega)
    have leftRoom:slot L w (h-1-k)+w ≤ T:=le_trans (ordered_slots L w _ h (by omega)) apart
    have rightStart:T ≤ slot T w k:=Nat.le_add_right .. 
    have step:rows 0 m (saved w h L T (k+1))=rows 0 prev (savedRows w h L T k):=by
      rw [saved,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,rows_append];rfl
    rw [step];constructor
    · intro i hi j
      by_cases last:i=k
      · subst i;rw [savedRows,copy_at _ _ _ _ (Or.inl (leftRoom.trans rightStart))]
        exact old _ (by have:=j.isLt;omega)
      · have before:=ordered_slots T w i k (by omega)
        exact (NativeBinary.copy_other w _ (slot T w k) _ prev (Or.inl (by have:=j.isLt;omega))).trans (done i (by omega) j)
    · intro i before
      exact (NativeBinary.copy_other w _ (slot T w k) i prev (Or.inl (by omega))).trans (old i before)

def savedChunks (w h L T : ℕ):=(List.range h).map (fun i=>Chunk.mk (savedRows w h L T i) [])
def reverseChunks (w h L T : ℕ):=savedChunks w h L T++[⟨NativeBinary.copyRows (h*w) T L,[]⟩]

theorem silent_chunks (xs : List α) (f : α → List Interpreter.Row) (m : ℤ → Bool):
    result (xs.map (fun i=>Chunk.mk (f i) [])) m=(rows 0 m (xs.flatMap f),[]):=by
  induction xs generalizing m with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.map_cons,result,Chunk.bits,List.map_nil,List.nil_append,Chunk.memory,List.flatMap_cons,rows_append,ih]

theorem reversal (w h L T : ℕ) (m : ℤ → Bool) (apart:L+h*w ≤ T):
    let E:=result (reverseChunks w h L T) m
    E.2=[] ∧ (∀i<h,∀j:Fin w,E.1 (slot L w i+j.val:ℕ)=m (slot L w (h-1-i)+j.val:ℕ)) ∧ 
      ∀i:ℕ,i<T → (i<L ∨ L+h*w ≤ i) → E.1 i=m i:=by
  let S:=rows 0 m (saved w h L T h)
  obtain ⟨prepared,old⟩:=saved_prefix w h L T h le_rfl apart m
  rw [reverseChunks,joined,savedChunks,silent_chunks]
  change []=[] ∧ (∀i<h,∀j:Fin w,rows 0 S (NativeBinary.copyRows (h*w) T L) (slot L w i+j.val:ℕ)=_) ∧ _
  refine ⟨rfl,?_,?_⟩
  · intro i hi j
    have bound:=ordered_slots 0 w i h hi
    simp only [slot,Nat.zero_add] at bound
    have idx:i*w+j.val<h*w:=by have:=j.isLt;omega
    have val:=copy_at (h*w) T L S (Or.inr apart) ⟨i*w+j.val,idx⟩
    simpa only [slot,Nat.add_assoc] using val.trans (by simpa only [slot,Nat.add_assoc] using prepared i hi j)
  · intro i before disj
    exact (NativeBinary.copy_other (h*w) T L i S disj).trans (old i before)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.reversal
