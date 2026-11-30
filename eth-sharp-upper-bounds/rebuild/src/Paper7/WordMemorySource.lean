import Paper7.WordMemoryVerifier

/-! Memory-verifier entry point for an arbitrary list of ordinary read/write
clock slots. The public row index supplies the time. Idle slots and padding
always read zero at a separate address. -/
namespace Paper7.WordSimulation.PackedLog
open MemoryLog Bitonic Arithmetic

structure Access (b B : ℕ) where
  address : Fin (2^b)
  write : Bool
  word : BitVec B
  deriving DecidableEq

def liftKey {b : ℕ} (a : Fin (2^b)) : Fin (2^(b+1)) := ⟨a.val,by
  rw [pow_succ]; have := a.isLt; omega⟩
def idleKey (b : ℕ) : Fin (2^(b+1)) := ⟨2^b,by rw [pow_succ]; have := Nat.two_pow_pos b; omega⟩

theorem live_ne_idle {b : ℕ} (a : Fin (2^b)) : liftKey a ≠ idleKey b := by
  intro h
  exact a.isLt.ne (congrArg Fin.val h)

theorem lift_injective {b : ℕ} : Function.Injective (liftKey (b := b)) := fun _ _ h =>
  Fin.ext (congrArg (Fin.val (n := 2^(b+1))) h)

def entry {b B : ℕ} (time : ℕ) (a : Option (Access b B)) : Event (Fin (2^(b+1))) (BitVec B) :=
  match a with
  | none => ⟨idleKey b,time,false,0⟩
  | some x => ⟨liftKey x.address,time,x.write,x.word⟩

def pack {b B t : ℕ} (addr : Fin (2^(b+1))) (tick : Fin (2^t)) (write : Bool) (word : BitVec B) :
    Code b B t :=
  (((BitVec.ofFin addr ++ BitVec.ofFin tick) ++ (BitVec.ofBool write ++ word)).cast
    (by unfold width; omega)).toFin

theorem unpack {b B t : ℕ} (a : Fin (2^(b+1))) (s : Fin (2^t)) (f : Bool) (v : BitVec B) :
    event b B t (pack a s f v) = ⟨a,s.val,f,v⟩ := by
  let x := pack a s f v
  have keyField : slice x (B+1+t) (b+1) = BitVec.ofFin a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [x,pack,slice,BitVec.ofFin_toFin,BitVec.getLsbD_extractLsb',decide_eq_true hi,
      Bool.true_and,BitVec.getLsbD_cast,BitVec.getLsbD_append]
    rw [if_neg (by omega),if_neg (by omega)]
    congr 1
    omega
  have timeField : slice x (B+1) t = BitVec.ofFin s := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [x,pack,slice,BitVec.ofFin_toFin,BitVec.getLsbD_extractLsb',decide_eq_true hi,
      Bool.true_and,BitVec.getLsbD_cast,BitVec.getLsbD_append]
    rw [if_neg (by omega),if_pos (by omega)]
    congr 1
    omega
  have dataField : slice x 0 B = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [x,pack,slice,BitVec.ofFin_toFin,BitVec.getLsbD_extractLsb',decide_eq_true hi,
      Bool.true_and,BitVec.getLsbD_cast,BitVec.getLsbD_append,Nat.zero_add,if_pos hi]
    rw [if_pos (by omega)]
  have flagBit : (BitVec.ofFin x).getLsbD B = f := by
    simp only [x,pack,BitVec.ofFin_toFin,BitVec.getLsbD_cast,BitVec.getLsbD_append]
    rw [if_pos (by omega),if_neg (Nat.lt_irrefl B)]
    simp
  change event b B t x = _
  simp [event,keyField,timeField,dataField,flagBit]

def encode {b B t : ℕ} (tick : Fin (2^t)) (a : Option (Access b B)) : Code b B t :=
  let e := entry tick.val a
  pack e.key tick e.write e.word

@[simp] theorem decode_encode {b B t : ℕ} (s : Fin (2^t)) (a : Option (Access b B)) :
    event b B t (encode s a) = entry s.val a := by
  cases a <;> simp [encode,unpack,entry]

/-- The original direct interpreter is indexed by just the b address bits. -/
def ordinary {b B : ℕ} (s : Fin (2^b) → BitVec B) : List (Option (Access b B)) → Bool
  | [] => true
  | none :: xs => ordinary s xs
  | some a :: xs => (a.write || decide (a.word = s a.address)) &&
      ordinary (Function.update s a.address a.word) xs

/-- A sorted-log dummy access has a dedicated location, always zero, at every
legal prefix. Genuine program locations correspond by their original bits. -/
theorem replay_entries {b B : ℕ} (xs : List (ℕ × Option (Access b B)))
    (s : Fin (2^b) → BitVec B) (v : Fin (2^(b+1)) → BitVec B)
    (active : ∀ a, v (liftKey a) = s a) (idle : v (idleKey b) = 0) :
    replay v (xs.map (fun p => entry p.1 p.2)) = ordinary s (xs.map Prod.snd) := by
  induction xs generalizing s v with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨clock,a⟩ := z
    cases a with
    | none =>
      simp only [List.map_cons,entry,replay,accepts,idle,decide_true,Bool.false_or,Bool.true_and,ordinary]
      apply ih
      · intro k
        rw [Function.update_of_ne (live_ne_idle k),active]
      · exact Function.update_self ..
    | some a =>
      simp only [List.map_cons,entry,replay,accepts,active,ordinary]
      congr 1
      apply ih
      · intro k
        by_cases h : k=a.address
        · subst k
          simp
        · rw [Function.update_of_ne (fun e => h (lift_injective e)),Function.update_of_ne h,active]
      · rwa [Function.update_of_ne (Ne.symm (live_ne_idle a.address))]

def sourceRows {b B : ℕ} (k : ℕ) (xs : List (Option (Access b B))) (i : ℕ) : Code b B k :=
  encode ⟨i%2^k,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ (xs[i]?.join)

def padded {b B : ℕ} (n : ℕ) (xs : List (Option (Access b B))) :=
  (List.range n).map (fun i => (i,xs[i]?.join))

theorem records_source {b B : ℕ} (k : ℕ) (xs : List (Option (Access b B))) :
    records b B k k (sourceRows k xs) =
      (padded (slots k) xs).map (fun p => entry p.1 p.2) := by
  simp only [records,values,padded,List.map_map]
  apply List.map_congr_left
  intro i hi
  have lt : i<2^k := by simpa [slots_pow] using List.mem_range.mp hi
  simp [sourceRows,Nat.mod_eq_of_lt lt]

theorem source_ordered {b B : ℕ} (k : ℕ) (xs : List (Option (Access b B))) :
    (records b B k k (sourceRows k xs)).Pairwise (fun a c => a.time<c.time) := by
  rw [records_source]
  simp only [padded,List.map_map,List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro a c lt
  cases ha : xs[a]?.join <;> cases hc : xs[c]?.join <;> simpa [Function.comp_def,entry,ha,hc] using lt

theorem padding_list {α : Type} (n : ℕ) (xs : List (Option α)) (fits : xs.length≤n) :
    (List.range n).map (fun i => xs[i]?.join) = xs ++ List.replicate (n-xs.length) none := by
  apply List.ext_getElem
  · simp
    omega
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range]
    by_cases inside : i<xs.length
    · rw [List.getElem_append_left inside,List.getElem?_eq_getElem inside]
      rfl
    · rw [List.getElem_append_right (by omega),List.getElem_replicate,List.getElem?_eq_none (by omega)]
      rfl

theorem skip_padding {b B : ℕ} (xs : List (Option (Access b B))) (n : ℕ)
    (s : Fin (2^b)→BitVec B) : ordinary s (xs++List.replicate n none) = ordinary s xs := by
  induction xs generalizing s with
  | nil => induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ,ordinary] using ih
  | cons a xs ih => cases a <;> simp [ordinary,ih]

/-- The caller supplies just its original list of deterministic-action slots.
Timestamps, sentinel address and all power-of-two padding are constructed. -/
theorem source_correct {b B : ℕ} (k : ℕ) (xs : List (Option (Access b B))) (fits : xs.length≤slots k) :
    (verify b B k k).run (stimulus k (width b B k) (sourceRows k xs)) () = true ↔
      ordinary (fun _ => 0) xs = true := by
  rw [verify_correct _ _ _ _ _ (source_ordered k xs),records_source,
    replay_entries _ (fun _ => 0) (fun _ => 0) (by simp) rfl]
  simp only [padded,List.map_map,Function.comp_def,padding_list _ xs fits,skip_padding]

end Paper7.WordSimulation.PackedLog
#print axioms Paper7.WordSimulation.PackedLog.source_correct
