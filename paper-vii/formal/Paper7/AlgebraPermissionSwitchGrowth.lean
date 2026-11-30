import Paper7.AlgebraPermissionSchedule

/-! At the printed parameter choices, each of the two one-route restrictions
has at least sqrt(N)/256 blocks on the actual permission CNF eventually. -/

namespace Paper7.PermissionSwitchGrowth

open Filter MainLayout PermissionSchedule TwoPrinted PhysicalCells
open scoped Classical Topology

def mainGroups (n : ℕ) := groups (Nat.clog 2 n) (Nat.clog 2 (Nat.clog 2 n))
def mainDepth (n : ℕ) := timeNodes (Nat.clog 2 n) (Nat.clog 2 (Nat.clog 2 n))

theorem parameters : ∀ᶠ n : ℕ in atTop,
    26 ≤ mainGroups n ∧ 0 < mainDepth n ∧ 0 < appendixDepth n := by
  have roots : ∀ᶠ L : ℕ in atTop, 26 ≤ groups L (Nat.clog 2 L) ∧ 0 < timeNodes L (Nat.clog 2 L) := by
    filter_upwards [MainSparse.clog_power_eventually (26^2) 4, size_tests 0] with L grow tests
    dsimp only at tests
    have many : 26 ≤ groups L (Nat.clog 2 L) :=
      Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (pow_pos tests.1 4)).mpr grow)
    exact ⟨many,by have := tests.2.2.1; have := tests.2.2.2.1; omega⟩
  filter_upwards [MainSparse.clog_atTop.eventually roots,
    MainSparse.clog_atTop.eventually (eventually_ge_atTop 131072)] with n m d
  exact ⟨m.1,m.2,by unfold appendixDepth; omega⟩

theorem blocks {N S : ℕ} (large : 16384 ≤ N) (positive : 0 < S) (size : S^256 ≤ 152*N^4) :
    128*S ≤ N ∧ N.sqrt ≤ 256*(N/(128*S)) := by
  have sm : S^2 ≤ N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 128 ≠ 0)).mp
    rw [←pow_mul]
    calc
      S^256 ≤ 152*N^4 := size
      _ ≤ N*N^4 := Nat.mul_le_mul_right _ (by omega)
      _ = N^5 := by ring
      _ ≤ N^128 := Nat.pow_le_pow_right (by omega) (by decide)
  have SR : S ≤ N.sqrt := Nat.le_sqrt'.mpr sm
  have r : 128 ≤ N.sqrt := Nat.le_sqrt'.mpr large
  have rr : N.sqrt * N.sqrt ≤ N := Nat.sqrt_le _
  have room : 128*S ≤ N := (Nat.mul_le_mul r SR).trans rr
  let k := N/(128*S)
  have next : N < 128*S*(k+1) := Nat.lt_mul_div_succ _ (by positivity)
  have scaled : N.sqrt*N.sqrt < N.sqrt*(128*(k+1)) := calc
    _ ≤ N := rr
    _ < 128*S*(k+1) := next
    _ ≤ 128*N.sqrt*(k+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ SR)
    _ = _ := by ring
  have rounded : N.sqrt < 128*(k+1) := Nat.lt_of_mul_lt_mul_left scaled
  change _ ∧ _ ≤ 256*k
  exact ⟨room,by omega⟩

set_option exponentiation.threshold 5000 in
theorem original : ∀ᶠ N : ℕ in atTop, ∀ (root : Fin N) (seed : Pins N → Bool),
    let n := PermissionSchedule.n root
    let s := PermissionSchedule.size root seed
    let M := mainSize n
    let D := appendixSize s
    26 ≤ mainGroups n ∧ 0 < mainDepth n ∧ 0 < appendixDepth s ∧
    M^256 ≤ 2*n ∧ D^4000 ≤ s ∧
    128*M ≤ N ∧ N.sqrt ≤ 256*(N/(128*M)) ∧
    128*D ≤ N ∧ N.sqrt ≤ 256*(N/(128*D)) := by
  obtain ⟨n₀,big⟩ := eventually_atTop.mp parameters
  filter_upwards [eventually_ge_atTop (max 16384 n₀), PrintedWidths.eventual] with N many ready
  intro root seed
  dsimp only
  let n := PermissionSchedule.n root
  let s := PermissionSchedule.size root seed
  have nLarge : 16384 ≤ N := (le_max_left ..).trans many
  have H := shape root seed (by omega)
  have nN : N ≤ n := H.1
  have ns : n ≤ s := Nat.le_add_right _ _
  have label := big n ((le_max_right ..).trans (many.trans nN))
  have pos := (big s ((le_max_right ..).trans (many.trans (nN.trans ns)))).2.2
  have nbound : n ≤ 76*N^4 := calc
    _ ≤ s := ns
    _ ≤ _ := H.2
    _ ≤ _ := printed_density root seed ready.1
    _ ≤ 19*(4*N^4) := Nat.mul_le_mul_left _ (PrintedWidths.population_upper (by omega))
    _ = _ := by ring
  have sbound : s ≤ 76*N^4 := calc
    _ ≤ _ := H.2
    _ ≤ _ := printed_density root seed ready.1
    _ ≤ 19*(4*N^4) := Nat.mul_le_mul_left _ (PrintedWidths.population_upper (by omega))
    _ = _ := by ring
  have mp := PermissionSchedule.main n (by omega)
  have dp := (appendix s (by omega)).2
  have mpos : 0 < mainSize n := pow_pos (by have := label.1; omega : 0 < mainGroups n) _
  have dpos : 0 < appendixSize s := Nat.pow_pos (by decide)
  have m := blocks nLarge mpos (mp.trans (by omega))
  have dh : (appendixSize s)^256 ≤ (appendixSize s)^4000 := Nat.pow_le_pow_right dpos (by decide)
  have d := blocks nLarge dpos (dh.trans (dp.trans (by omega)))
  exact ⟨label.1,label.2.1,pos,mp,dp,m.1,m.2,d.1,d.2⟩

local instance (N : ℕ) : Nonempty (Fin (printedK N)) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

theorem layouts (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] :
    ∀ᶠ N : ℕ in atTop, ∀ (root : Fin N) (seed : Pins N → Bool) (u v : ℕ) (g : Layouts u v A root seed),
    Fintype.card A = mainGroups (PermissionSchedule.n root) →
    u+1 = mainDepth (PermissionSchedule.n root) → v+1 = appendixDepth (PermissionSchedule.size root seed) →
    let M := Fintype.card A ^ (u+1)
    let D := 64 ^ (v+1)
    (MainLoad g → ∃ s : WordRestriction.Source N (N/(128*M)) (printedK N) u A,
      (∀ p, mainOwner g (WordRestriction.pin s p) = s.words p.2) ∧ N.sqrt ≤ 256 * (N/(128*M))) ∧
    (∀ Δ, 2*(cellCount v)^2*Δ ≤ wires root seed → Collision g Δ →
      ∃ s : WordRestriction.Source N (N/(128*D)) (printedK N) v (Fin 64),
      (∀ p, appendixOwner g (WordRestriction.pin s p) = s.words p.2) ∧ N.sqrt ≤ 256 * (N/(128*D))) := by
  filter_upwards [original, PrintedWidths.eventual] with N size ready
  intro root seed u v g alphabet um vd
  dsimp only
  have fees := size root seed
  dsimp only at fees
  have m : Fintype.card A ^ (u+1) = mainSize (PermissionSchedule.n root) := by
    rw [alphabet,um]; rfl
  have d : 64 ^ (v+1) = appendixSize (PermissionSchedule.size root seed) := by
    rw [vd]; rfl
  have dense := printed_density root seed ready.1
  constructor
  · intro load
    obtain ⟨s,owners⟩ := PhysicalCells.direct_main root seed (mainCell g) load dense
      (by have := fees.1; omega) (by rw [m]; exact fees.2.2.2.2.2.1)
    exact ⟨s,owners,m ▸ fees.2.2.2.2.2.2.1⟩
  · intro Δ enough collision
    have load := TwoPrinted.live_load g Δ enough collision
    have found := PhysicalCells.appendix_D root seed (liveCell g)
      (by simpa only [Fintype.card_fin] using load) dense (by decide)
      (by rw [Fintype.card_fin,d]; exact fees.2.2.2.2.2.2.2.1)
    obtain ⟨s,owners⟩ := found
    exact ⟨s,owners,d ▸ fees.2.2.2.2.2.2.2.2⟩

#print axioms parameters
#print axioms blocks
#print axioms original
#print axioms layouts

end Paper7.PermissionSwitchGrowth
