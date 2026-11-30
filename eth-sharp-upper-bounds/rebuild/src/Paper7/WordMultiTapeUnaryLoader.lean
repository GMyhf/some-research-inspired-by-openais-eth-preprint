import Paper7.WordMultiTapePlacedState
import Paper7.WordMultiTapeCounterCompact

/-! Finite unary parameters live on one spare track of each physical
counter tape. The real loader marks the origins on the low tracks, then
moves every head at unit speed until it reaches the end of its own word.
The extra input track is preserved and omitted by subsequent placement. -/
namespace Paper7.WordSimulation.MultiTape.UnaryLoader

def bit (n : ℕ) (z : ℤ) := decide (0≤z ∧ z<(n:ℤ))

def tapes (ns : Fin k→ℕ) (marked : Bool) : Fin (k+1)→ℤ→Fin (b+1)→Bool :=
  Fin.lastCases (fun _ _=>false) (fun i z=>Fin.lastCases (bit (ns i) z) (fun _=>marked && decide (z=0)))

def raw (ns : Fin k→ℕ) : Config 1 (k+1) (b+1) := ⟨fun _=>false,fun _=>0,tapes ns false⟩
def after (ns : Fin k→ℕ) (j : ℕ) : Config 1 (k+1) (b+1) :=
  ⟨fun _=>true,Fin.lastCases 0 (fun i=>(min (ns i) j:ℕ)),tapes ns true⟩

def mark (v : Query 1 (k+1) (b+1)→Bool) : Action 1 (k+1) (b+1) :=
  ⟨fun _=>true,Fin.lastCases (fun h=>v (.inr (Fin.last k,h))) (fun i=>Fin.lastCases (v (.inr (i.castSucc,Fin.last b))) (fun _=>true)),fun _=>1⟩

def slide (v : Query 1 (k+1) (b+1)→Bool) : Action 1 (k+1) (b+1) :=
  ⟨fun _=>true,fun i h=>v (.inr (i,h)),Fin.lastCases 1 (fun i=>if v (.inr (i.castSucc,Fin.last b)) then 2 else 1)⟩

def instruction (v : Query 1 (k+1) (b+1)→Bool) : Option (Action 1 (k+1) (b+1)) :=
  if v (.inl 0) then (if ∀i : Fin k,v (.inr (i.castSucc,Fin.last b))=false then none else some (slide v)) else some (mark v)

def machine (k b : ℕ) : Machine 1 (k+1) (b+1) :=
  ⟨Vector.ofFn (fun i=>instruction (decodeKey i))⟩

theorem fetched (C : Config 1 (k+1) (b+1)) : (machine k b).table[code (read C)]=instruction (read C) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]

theorem mark_origins (ns : Fin k→ℕ) : step (machine k b) (raw ns)=after ns 0 := by
  have table : (machine k b).table[code (read (raw ns))]=some (mark (read (raw ns))):=by rw [fetched];rfl
  change applyAction (((machine k b).table[code (read (raw ns))]).getD _) _=_
  rw [table]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [raw,mark,displacement]
    · simp [raw,mark,displacement]
  · funext i z h
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [raw,mark,read,tapes]
    · refine Fin.lastCases ?_ (fun t=>?_) h
      · simp only [raw,mark,read,Sum.elim_inr,tapes,Fin.lastCases_castSucc,Fin.lastCases_last]
        by_cases eq:z=0 <;> simp [eq]
      · simp [raw,mark,tapes,Fin.lastCases_castSucc]

theorem signal (ns : Fin k→ℕ) (j : ℕ) (i : Fin k) :
    read (after (b := b) ns j) (.inr (i.castSucc,Fin.last b))=decide (j<ns i) := by
  simp only [read,after,tapes,Sum.elim_inr,Fin.lastCases_castSucc,Fin.lastCases_last,bit]
  by_cases h:j<ns i
  · simp [h,Nat.min_eq_right h.le]
  · simp [h,Nat.min_eq_left (Nat.le_of_not_gt h)]

theorem head_step (n j : ℕ) :
    (min n j:ℕ)+(displacement (if decide (j<n) then 2 else 1))=(min n (j+1):ℕ) := by
  by_cases h:j<n <;> simp [h,displacement] <;> omega

theorem movement (ns : Fin k→ℕ) (j : ℕ) :
    applyAction (slide (read (after (b := b) ns j))) (after ns j)=after ns (j+1) := by
  let C:=after (b := b) ns j
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun t=>?_) i
    · simp [after,slide,displacement]
    · simp only [after,slide,Fin.lastCases_castSucc]
      change (min (ns t) j:ℕ)+displacement (if read (after (b := b) ns j) (.inr (t.castSucc,Fin.last b)) then 2 else 1)=_
      rw [signal];exact head_step _ _
  · funext i z h
    change (if z=C.head i then C.tape i (C.head i) h else C.tape i z h)=C.tape i z h
    by_cases eq:z=C.head i <;> simp [eq]

end Paper7.WordSimulation.MultiTape.UnaryLoader
#print axioms Paper7.WordSimulation.MultiTape.UnaryLoader.mark_origins
#print axioms Paper7.WordSimulation.MultiTape.UnaryLoader.movement
