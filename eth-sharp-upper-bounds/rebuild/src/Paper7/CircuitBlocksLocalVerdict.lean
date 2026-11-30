import Paper7.CircuitBlocksLocalAssignments
import Paper7.WordSimulationPrimitives

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF Placed
open scoped BigOperators
variable (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g)

def badRow (owner exported value supplied output:Bool):Bool:=owner && ((exported && !(value==supplied)) || (output && !value))
theorem row_test (vis a z:Bool) (Q:Prop) [Decidable Q]: (¬badRow true vis a z (decide Q)=true) ↔ (vis=true→a=z) ∧ (Q→a=true):=by
  cases vis <;>cases a <;>cases z <;>by_cases h:Q <;>simp [badRow,h]

def verdict (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool):Bool:=
  !(List.finRange g).any (fun t=>badRow (decide (O.gate t=j)) (marks O p j (addr (w:=w) (.inr t)))
    (localValues O p j Y x t) (portBit O p j Y (.inr t)) (decide (t=o)))

theorem home_pin (t:Fin g) (home:O.gate t=j):marks O p j (addr (w:=w) (.inr t))=(placement O p).exportGate t:=by
  change pinned O p (addr (w:=w) (.inr t)) j.val=exported O p (.inr t);rw [pin_correct,show producer O (.inr t)=j from home];simp

theorem passes (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool):
    verdict O p j o Y x=true ↔ (placement O p).Patch p o (boundaryData O p j Y) j (shadow O p j x):=by
  let V:=localValues O p j Y x
  have no_:(verdict O p j o Y x=true)↔∀t:Fin g,O.gate t=j→
      ((placement O p).exportGate t=true→V t=portBit O p j Y (.inr t)) ∧ (t=o→V t=true):=by
    simp only [verdict,Bool.not_eq_true',List.any_eq_false,List.mem_finRange,true_implies]
    apply forall_congr';intro t;by_cases home:O.gate t=j
    · rw [home_pin O p j t home]
      simp only [home,decide_true,true_implies];exact row_test _ _ _ _
    · simp [badRow,home]
  rw [no_];let P:=placement O p
  have val:(V=P.run p j (boundaryData O p j Y) (shadow O p j x)):=local_values ..
  constructor
  · intro all_;refine ⟨?_,?_⟩
    · intro t home exp;exact (congrFun val t).symm.trans ((all_ t home).1 exp)
    · intro home;exact (congrFun val o).symm.trans ((all_ o home).2 rfl)
  · intro patch t home;refine ⟨?_,?_⟩
    · intro exp;exact (congrFun val t).trans (patch.1 t home exp)
    · rintro rfl;exact (congrFun val t).trans (patch.2 home)

def digits (n i:ℕ):Fin n→Bool:=fun j=>i.testBit j.val
def digitOrder (n:ℕ):Fin (2^n)≃(Fin n→Bool) where
  toFun i:=digits n i.val
  invFun m:=(WordSimulation.bitWord m).toFin
  left_inv i:=by
    have d:digits n i.val=WordSimulation.bits (BitVec.ofFin i):=rfl
    change (WordSimulation.bitWord (digits n i.val)).toFin=i;rw [d,WordSimulation.bitWord_bits,BitVec.toFin_ofFin]
  right_inv x:=funext (fun i=>WordSimulation.bitWord_digit x i)

def tally (Y:Fin (arity O p j)→Bool) (k:ℕ):ℕ:=∑t∈Finset.range k,(verdict O p j o Y (digits _ t)).toNat

theorem tally_succ (Y:Fin (arity O p j)→Bool) (k:ℕ):tally O p j o Y (k+1)=tally O p j o Y k+(verdict O p j o Y (digits _ k)).toNat:=Finset.sum_range_succ _ _
theorem tally_le (Y:Fin (arity O p j)→Bool) (k:ℕ):tally O p j o Y k≤k:=by
  induction k with
  | zero=>simp [tally]
  | succ k ih=>rw [tally_succ];have z:=Bool.toNat_le (verdict O p j o Y (digits _ k));omega

theorem entry_count (Y:Fin (arity O p j)→Bool):
    (tally O p j o Y (2^hidden O p j):ℤ)=localCount O p o j (fun q=>Y (portOrder O p j q)):=by
  classical
  let h:=hidden O p j;let T:=verdict O p j o Y;let P:=placement O p
  have exact_:tally O p j o Y (2^h)=Nat.card {x:Fin h→Bool // T x=true}:=by
    change (∑t∈Finset.range (2^h),(T (digits h t)).toNat)=_
    rw [←Fin.sum_univ_eq_sum_range (fun t=>(T (digits h t)).toNat)]
    change (∑t:Fin (2^h),(T (digitOrder h t)).toNat)=_
    rw [(digitOrder h).sum_comp (fun x=>(T x).toNat),Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    apply Finset.sum_congr rfl;intro x _;cases e:T x <;>rfl
  let e:(Fin h→Bool)≃(P.Priv j→Bool):=Equiv.arrowCongr (privateOrder O p j).symm (.refl _)
  have change_:Nat.card {x:Fin h→Bool // T x=true}=P.entry p o (boundaryData O p j Y) j:=
    Nat.card_congr (Equiv.subtypeEquiv e (fun x=>passes O p j o Y x))
  change (tally O p j o Y (2^h):ℤ)=(P.entry p o (padded O p j Y) j:ℤ)
  rw [padded_eq,exact_,change_]

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.entry_count

