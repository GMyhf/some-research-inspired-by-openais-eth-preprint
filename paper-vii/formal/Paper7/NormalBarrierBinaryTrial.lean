import Paper7.NormalBarrierPathAssembly
import Paper7.NormalBarrierPortBudget
import Paper7.NormalBarrierQuarter
import Paper7.NormalBarrierExtension

/-! The complete finite binary experiment.  The distribution is uniform
over the w field words and the e binary entries of a linear readout.
All returned scalars come from the new two-ended Boolean host. -/

noncomputable section
namespace Paper7.NormalBarrier.BitPath
open scoped BigOperators
open Fingerprint StatePath Module
variable {E S:Type*} [Fintype E] [Fintype S] [DecidableEq S] {w:ℕ}
local instance : Fintype (Extension w) := Fintype.ofFinite _
local instance : DecidableEq (Extension w) := Classical.decEq _

abbrev Seed (w:ℕ) := (Fin w→Extension w)×(Fin (degree w)→Bit)
def instanceFor (H:Host E S w) (pair:Seed w) :=
  network H (basis w) (enough_states w) (unitState w) (dual (basis w) pair.2) pair.1

def output (H:Host E S w) (pair:Seed w) := contract (instanceFor H pair) (Fin.elim0:Fin 0→Bit)
def accepting (H:Host E S w) := Finset.univ.filter (fun q:Seed w => output H q≠0)
def failing (H:Host E S w) := Finset.univ.filter (fun q:Seed w => output H q=0)

theorem exact_output (H:Host E S w) (distinct:Function.Injective H.wire) (pair:Seed w) :
    output H pair=dual (basis w) pair.2 (contract H pair.1) :=
  binaryRoot H distinct (basis w) (enough_states w) (unitState w) (basis_one w) _ _

theorem binary_trial (H:Host E S w) (distinct:Function.Injective H.wire) (W:Finset (Finset (Fin w))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) :
    Fintype.card (Seed w)≤4*(accepting H).card ∧
      2*(Fintype.piFinset (fun _:Fin 3 => failing H)).card<Fintype.card (Fin 3→Seed w) := by
  have space : 2*w≤Fintype.card (Extension w) := by
    rw [←Nat.card_eq_fintype_card,field_size]
    exact (Nat.le_succ _).trans (room_for_weights w)
  have eq : accepting H=trials H (basis w) := by simp only [accepting,trials,exact_output H distinct]
  have one := quarter H (basis w) W yes odd no space
  rw [←eq] at one
  refine ⟨one,three_trials (failing H) (accepting H) ?_ one⟩
  simpa [failing,accepting] using Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ:Finset (Seed w))) (fun q => output H q=0)

theorem empty_root (H:Host E S w) (distinct:Function.Injective H.wire) (no:∀A,(extensions H A).card=0)
    (q:Seed w) : output H q=0 := by rw [exact_output H distinct,no_false_hit H no,map_zero]

omit [Fintype S] [DecidableEq S] in
theorem actual_shape (H:Host E S w) (distinct:Function.Injective H.wire) (q:Seed w) (Δ:ℕ)
    (budget:∀s,(ports H.endpt s).card≤Δ) :
    Fintype.card (Edge E w (groups w (bundleBits w)) (bundleBits w))≤Fintype.card E+3*w+2*bundleBits w ∧
      ∀s,(ports (instanceFor H q).endpt s).card≤max Δ (3*bundleBits w) :=
  ⟨extra_wires ..,degree_bound H distinct (bundle_pos w) Δ budget⟩

end Paper7.NormalBarrier.BitPath

#print axioms Paper7.NormalBarrier.BitPath.binary_trial
#print axioms Paper7.NormalBarrier.BitPath.actual_shape
