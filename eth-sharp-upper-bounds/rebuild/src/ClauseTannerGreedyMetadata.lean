import ClauseTannerMeasured
import ClauseScheduleTally
import CanonicalDimensionsPrints

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open Paper7.NativePublicNumbers (logarithm_from)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open ETHSharpOuter.BinaryCodeParams

def TannerLeaf.slots (k : Nat) (s : TannerLeaf) := distanceDenom s.m (s.B k)
def TannerLeaf.radixWidth (s : TannerLeaf) := Nat.log 2 (2*s.m)+1
def TannerLeaf.addrWidth (k : Nat) (s : TannerLeaf) := s.slots k*s.radixWidth

def TannerLeaf.greedyMetadata (k : Nat) (s : TannerLeaf) :=
  pair (tally s.val.1) (pair (tally (2*s.m)) (pair (tally (s.slots k)) (tally (s.addrWidth k))))

private theorem print_mul {α : Type} (src : α→Word) (x y : α→Nat)
    (a : Prints src (fun s=>tally (x s))) (b : Prints src (fun s=>tally (y s))) :
    Prints src (fun s=>tally (x s*y s)) := by
  have h : Prints src (fun s=>tally (((Term.var 0 : Term 2).times (.var 1)).eval (![x s,y s]))) := by
    apply term src (by decide : 2≤252) (fun s=>![x s,y s]) _ ((Term.var 0 : Term 2).times (.var 1))
    intro j
    fin_cases j
    · exact a
    · exact b
  apply h.congr
  intro s
  rw [Term.times_value]
  rfl

theorem greedySlots_pos (k : Nat) (s : TannerLeaf) : 0<s.slots k := by
  have hb : 0<s.B k := by unfold TannerLeaf.B certifiedB occurrenceCap; positivity
  have hl : 0<logSize s.m := by
    unfold logSize
    exact Nat.zero_lt_succ _
  unfold TannerLeaf.slots distanceDenom
  positivity

theorem greedy_addr_fits (k : Nat) (s : TannerLeaf) : s.m≤2^s.addrWidth k := by
  have b : 2*s.m<2^s.radixWidth := Nat.lt_pow_succ_log_self (by decide : 1<2) (2*s.m)
  have r : s.radixWidth≤s.addrWidth k := by
    unfold TannerLeaf.addrWidth
    exact Nat.le_mul_of_pos_left _ (greedySlots_pos k s)
  exact (show s.m≤2*s.m by omega).trans
    (b.le.trans (Nat.pow_le_pow_right (by decide : 0<2) r))

theorem greedy_limit_fits (k : Nat) (s : TannerLeaf) :
    (2*s.m)^s.slots k<2^(s.addrWidth k+1) := by
  have b : 2*s.m<2^s.radixWidth := Nat.lt_pow_succ_log_self (by decide : 1<2) (2*s.m)
  have h : (2*s.m)^s.slots k ≤ (2^s.radixWidth)^s.slots k := Nat.pow_le_pow_left b.le _
  rw [←pow_mul,mul_comm s.radixWidth] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))

/-- All fields measured on canonical source; sizes, never large ranks, are unary. -/
theorem actual_greedy_metadata (k : Nat) :
    Prints leafWire (TannerLeaf.greedyMetadata k) := by
  let c := SharpUpper.Canonical.Physical.CPCursor.prints_dimensions_and_body.reindex (fun s : TannerLeaf=>s.val)
  have n : Prints leafWire (fun s=>tally s.val.1) := c.first
  have m : Prints leafWire (fun s=>tally s.m) := c.second.first
  have B := (actual_canonical_B k).reindex (fun s : TannerLeaf=>⟨s.val,s.property.1⟩)
  have P := actual_distance_tally leafWire TannerLeaf.m (TannerLeaf.B k)
    (fun s=>s.property.2) m B
  have md : Prints leafWire (fun s=>tally (2*s.m)) := by
    apply (m.append m).congr
    intro s
    simp [tally,Nat.two_mul]
  have f := logarithm_from leafWire (fun s=>2*s.m+1) (fun _=>Nat.zero_lt_succ _) md.successor
  have width : Prints leafWire (fun s=>tally s.radixWidth) := by
    apply f.congr
    intro s
    have h : 0<s.m := s.property.2
    exact congrArg tally (clog_succ_eq_log_add (2*s.m) (by omega))
  have W := print_mul leafWire (TannerLeaf.slots k) TannerLeaf.radixWidth P width
  exact n.both (md.both (P.both W))

theorem actual_measured_greedy_address (k : Nat) :
    Prints leafWire (fun s=>pair (tally (s.addrWidth k)) (leafWire s)) :=
  (actual_greedy_metadata k).second.second.second.both (copy leafWire)

#print axioms greedySlots_pos
#print axioms greedy_addr_fits
#print axioms greedy_limit_fits
#print axioms actual_greedy_metadata
#print axioms actual_measured_greedy_address
end SharpETH.GeneralSender.ClauseBank


