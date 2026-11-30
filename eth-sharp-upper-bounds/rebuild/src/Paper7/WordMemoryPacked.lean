import Paper7.WordMemorySortCircuit

/-! The fixed-width memory-log wire format is an unsigned concatenation of
address (with one extra bit for idle rows), global time, write flag and data.
Thus sorting full words orders genuine records by address and time. -/
namespace Paper7.WordSimulation.PackedLog
open MemoryLog Bitonic

def width (b B t : ℕ) := B+1+t+(b+1)
abbrev Code (b B t : ℕ) := Fin (2^(width b B t))

def slice {w : ℕ} (x : Fin (2^w)) (off len : ℕ) : BitVec len :=
  (BitVec.ofFin x).extractLsb' off len

def event (b B t : ℕ) (x : Code b B t) : Event (Fin (2^(b+1))) (BitVec B) :=
  ⟨(slice x (B+1+t) (b+1)).toFin,(slice x (B+1) t).toNat,
    (BitVec.ofFin x).getLsbD B,slice x 0 B⟩

theorem slice_value {w : ℕ} (x : Fin (2^w)) (off len : ℕ) :
    (slice x off len).toNat = x.val / 2^off % 2^len := by
  simp [slice,BitVec.extractLsb',Nat.shiftRight_eq_div_pow]

theorem key_value (b B t : ℕ) (x : Code b B t) :
    (event b B t x).key.val = x.val / 2^(B+1+t) := by
  change (slice x _ _).toNat = _
  rw [slice_value,Nat.mod_eq_of_lt]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [Nat.mul_comm,←pow_add]
  exact x.isLt

theorem time_value (b B t : ℕ) (x : Code b B t) :
    (event b B t x).time = x.val / 2^(B+1) % 2^t := slice_value x (B+1) t

theorem ranked (b B t : ℕ) {x y : Code b B t} (le : x≤y)
    (nt : (event b B t x).time ≠ (event b B t y).time) :
    Before (event b B t x) (event b B t y) := by
  have ordered := Nat.div_le_div_right (c := 2^(B+1+t)) (show x.val≤y.val from le)
  rw [←key_value,←key_value] at ordered
  rcases lt_or_eq_of_le ordered with lt | eq
  · exact Or.inl lt
  · refine Or.inr ⟨Fin.ext eq,lt_of_le_of_ne ?_ nt⟩
    rw [key_value,key_value,pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at eq
    rw [time_value,time_value]
    have early := Nat.div_le_div_right (c := 2^(B+1)) (show x.val≤y.val from le)
    have a := Nat.mod_add_div (x.val/2^(B+1)) (2^t)
    have b' := Nat.mod_add_div (y.val/2^(B+1)) (2^t)
    rw [eq] at a
    omega

def records (b B t k : ℕ) (x : ℕ → Code b B t) :=
  (values (slots k) x).map (event b B t)

theorem sorted_scan (b B t k : ℕ) (x : ℕ → Code b B t)
    (chron : (records b B t k x).Pairwise fun a c => a.time<c.time) :
    scan (0 : BitVec B) none (records b B t k ((sort k).run x)) = true ↔
      replay (fun _ => 0) (records b B t k x) = true := by
  let e := event b B t
  let original := values (slots k) x
  let sorted := values (slots k) ((sort k).run x)
  have perm : original.Perm sorted := (sort k).permutation x
  have unique := (List.pairwise_map.mp chron).imp (fun {a c} h => Nat.ne_of_lt h)
  have separated : sorted.Pairwise (fun a c => (e a).time ≠ (e c).time) :=
    perm.pairwise unique (fun h => Ne.symm h)
  apply correct _ _ _ chron _ (perm.map e)
  apply List.pairwise_map.mpr
  exact (sort_pairwise k x).imp₂ (fun _ _ h => ranked b B t h) separated

end Paper7.WordSimulation.PackedLog
#print axioms Paper7.WordSimulation.PackedLog.sorted_scan
