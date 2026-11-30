import Paper7.NormalBarrierQuotientWalshHalves
import Paper7.WordMultiTapeComposition
import Paper7.QuadraticVerifierPhysicalReplaySpace

/-! The counted midpoint search hands its actual head positions and tapes
directly to the butterfly machine. All three heads start at the origin. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming FinitePrecision
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def entryControl := ctl.put (forward true entry)
def staged := Sequential.machine Midpoint.counter machine_ entryControl
def begin (xs : List Digit) := let f := sym (none : Digit) xs
  Sequential.leftState entryControl (config Midpoint.code_ f f ⟨.first,0,0,[]⟩)
def done (xs result : List Digit) (N : ℕ) := let f := sym (none : Digit) xs
  Sequential.rightState (Midpoint.ctrl.put .done_) (config prog f f ⟨finish_,N,2*N,result⟩)

theorem marked (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :
    ∀ d ∈ file n xs, d.isSome = true := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · rcases List.mem_map.mp h with ⟨c,_,rfl⟩
    rfl
  · rcases List.mem_map.mp h with ⟨c,_,rfl⟩
    rfl

theorem stage (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :
    let bs := file n xs
    let N := cells n xs
    let start := begin bs
    let last := done bs (Interleave.answer n xs) N
    ∃ t ≤ 7*N+4, run staged start t = last ∧
      staged.table[code (read last)] = none ∧ Contained staged start t (7*N+4) := by
  let bs := file n xs
  let N := cells n xs
  let f := sym (none : Digit) bs
  let start := config Midpoint.code_ f f ⟨.first,0,0,[]⟩
  let mid := config Midpoint.code_ f f ⟨.done_,0,N,[]⟩
  let high := config prog f f ⟨forward true entry,0,N,[]⟩
  have len : bs.length = 2*N := by
    rw [show bs = firstHalf n xs ++ secondHalf n xs from rfl,List.length_append,
      (half_lengths n xs).1,(half_lengths n xs).2,two_mul]
  have m := Midpoint.physical bs N len (marked n xs)
  obtain ⟨first,halt₁⟩ := m
  change run Midpoint.counter start (4*N+2) = mid at first
  have enter : Sequential.transfer entryControl mid = high := by
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,rfl,?_⟩
    funext i z k
    fin_cases i
    · rfl
    · rfl
    · change output (sym (none : Port) [] z) k = symbol.put (sym (none : Digit) [] z) k
      simp only [sym,List.getElem?_nil,Option.getD_none,ite_self]
      rfl
  have stopped₁ : Midpoint.counter.table[code (read (run Midpoint.counter start (4*N+2)))] = none :=
    first ▸ halt₁
  obtain ⟨second,halt₂⟩ := from_halves n xs
  obtain ⟨v,cost,h⟩ := Sequential.execute_by Midpoint.counter machine_ entryControl entryControl start
    (4*N+2) (3*N+1) stopped₁
  rw [first,enter] at h
  change run machine_ high (3*N+1) = _ at second
  rw [second] at h
  have price : v ≤ 7*N+4 := by omega
  refine ⟨v,price,h,(Sequential.right_stopped ..).mpr halt₂,?_⟩
  intro j hj i
  have dist := reach staged (begin bs) j i
  have zero : (begin bs).head i = 0 := by fin_cases i <;> rfl
  rw [zero] at dist
  change -(7*N+4:ℕ) ≤ (run staged (begin bs) j).head i ∧ (run staged (begin bs) j).head i ≤ (7*N+4:ℕ)
  omega

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct.stage
