import BinaryRadixRun
import TrialSlot

namespace SharpETH.GeneralSender.Radix
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open DivLoop
open ETHSharpOuter.BinaryGreedyRank
open NativeDfsLeaf.MaskFile (mask)

theorem read_num (xs : List Bool) :
    BitStream.readLow xs.length xs = some (num xs, []) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.length_cons,BitStream.readLow,ih]
    cases b <;> rfl

theorem num_mask {w n : Nat} (fits : n<2^w) : num (mask w n)=n := by
  have h := read_num (mask w n)
  rw [NativeDfsLeaf.MaskFile.size] at h
  have e := BitStream.low_inverse w n fits []
  change BitStream.readLow w (mask w n) = some (n,[]) at e
  rw [e] at h
  exact congrArg Prod.fst (Option.some.inj h).symm

def outerRequest (w m p j : Nat)
    (positive : 0<m) (cap : 2*m≤2^w) : Request where
  slots:=p
  digit:=
    { w:=w, d:=(2*m : Nat), current:=mask w j,
      positive:=by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show 2*m<2^(w+1) by
        rw [pow_succ]; have := Nat.two_pow_pos w; omega)]; omega
      cap:= by rw [ZMod.val_natCast]; exact (Nat.mod_le _ _).trans cap }

theorem outer_request_output (w m p j : Nat) (positive : 0<m) (cap : 2*m≤2^w)
    (fits : j<2^w) :
    (outerRequest w m p j positive cap).out =
      SharpUpper.Canonical.serial ((List.range p).map (fun i=>mask w ((j/(2*m)^i)%(2*m)))) := by
  have e : (outerRequest w m p j positive cap).digit.d.val=2*m := by
    change ((2*m : Nat):Word (w+1)).val=2*m
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [pow_succ]; have := Nat.two_pow_pos w; omega
  rw [rank_output,e]
  change SharpUpper.Canonical.serial
    ((List.range p).map (fun i=>BitStream.low w ((num (mask w j)/(2*m)^i)%(2*m)) [])) = _
  rw [num_mask fits]
  rfl

theorem outer_digit_fields (w m p j : Nat) (positive : 0<m) (cap : 2*m≤2^w)
    (hj : j<(2*m)^p) (i : Fin p) :
    let d := (j/(2*m)^i.val)%(2*m)
    num (mask w d)=d ∧
      (trialAt m p (Nat.zero_lt_of_lt hj) j i).1.val=d/2 ∧
      (trialAt m p (Nat.zero_lt_of_lt hj) j i).2=decide (d%2=1) := by
  let d := (j/(2*m)^i.val)%(2*m)
  have bound : d<2^w := (Nat.mod_lt _ (by omega)).trans_le cap
  exact ⟨num_mask bound,(trial_slot m p j (Nat.zero_lt_of_lt hj) hj i).1,
    (trial_slot m p j (Nat.zero_lt_of_lt hj) hj i).2⟩

/-- Retained candidate-body bridge. Metadata must occur on the actual
input and is not reconstructed from the semantic rank. -/
structure Packet where
  request : Request
  body : List Bool

def Packet.meta (s : Packet) := pair (tally s.request.digit.w)
  (pair (encode (s.request.digit.w+1) s.request.digit.d) (tally s.request.slots))
def Packet.src (s : Packet) := pair s.meta (pair s.request.digit.current s.body)
def Packet.out (s : Packet) := pair s.request.out s.body

theorem retained_candidate : Computes Packet.src Packet.out := by
  have file := copy Packet.src
  have md := file.first
  have w := md.first
  have ds := md.second.first
  have fuel := md.second.second
  have rank := file.second.first
  have ingress : Prints Packet.src (fun x=>x.request.src) := (w.both (ds.both rank)).both fuel
  exact (ingress.computes.then_ (rank_digit_producer.reindex Packet.request)).both file.second.second.computes

#print axioms outer_request_output
#print axioms outer_digit_fields
#print axioms retained_candidate
end SharpETH.GeneralSender.Radix
