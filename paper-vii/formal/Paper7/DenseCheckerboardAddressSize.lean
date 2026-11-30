import Paper7.DenseCheckerboardBatch

/-! Size of the physically supplied request fields for a specified
native visit. This bound uses the actual source width, wire count
and exponent budget of each issued address. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.Storage DenseCreation
open NativePhysicalSlots.Packing MainUniform MainUniform.Numbers
variable {α:Type} (m:α→ℕ) (f:α→DenseChild.Address)
def ticketFields (q:DenseChild.Address):Files.Word:=
  pair (tally q.from_.t.val.val) (pair (tally q.from_.g.val) (pair (tally q.from_.j.val) q.ticket.address))
theorem ticket_size (C:ℕ) (scale_:Small m (fun x=>(f x).S)) (wires:Small m (fun x=>(f x).m))
    (cap:∀x,(f x).root.base.p≤C*((f x).S+1)):
    Small m (fun x=>(ticketFields (f x)).length):=by
  have l:Small m (fun x=>2^(f x).g.s.a):=wires.of_le (fun x=>Storage.area (f x).root.parent)
  have width:Small m (fun x=>(f x).w):=(scale_.polynomial (C+80) 4).of_le (fun x=>(f x).width C (cap x))
  have arity:Small m (fun x=>2^((f x).g.d.val+1)):=l.of_le (fun x=>Nat.pow_le_pow_right (by decide) (f x).g.d.isLt)
  have seats:Small m (fun x=>packets (f x).g.s.tag):=((Small.const m 3).mul wires).of_le (fun x=>Storage.packet_limit (f x).root.parent)
  have bytes:Small m (fun x=>(f x).ticket.address.length):=by
    have n:=width.of_le (b:=fun x=>(f x).w.size) (fun _=>Nat.size_le.mpr Nat.lt_two_pow_self)
    have k:=width.of_le (b:=fun x=>(f x).w-1) (fun _=>Nat.sub_le ..)
    simpa only [Storage.address_bytes] using ((n.mul k).mul arity).mul seats
  have samples:Small m (fun x=>(f x).from_.j.val):=by
    apply ((Small.const m 1).add (wires.mul ((Small.const m 2).mul l))).of_le;intro x
    have actual:(f x).from_.j.val<1+(f x).m*(2*2^(f x).g.s.a-1):=(f x).from_.j.isLt
    exact actual.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) 1)
  have node_:Small m (fun x=>(f x).from_.t.val.val):=((Small.const m 2).mul l).of_le (fun x=>
    (show (f x).from_.t.val.val<2^((f x).g.s.a+1) from ZMod.val_lt _).le.trans_eq (pow_succ' ..))
  have group_:Small m (fun x=>(f x).from_.g.val):=(Small.const m 64).of_le (fun x=>(f x).from_.g.isLt.le)
  unfold ticketFields
  apply Small.pair _ (Small.pair _ (Small.pair _ bytes))
  · simpa only [tally,List.length_replicate] using node_
  · simpa only [tally,List.length_replicate] using group_
  · simpa only [tally,List.length_replicate] using samples
end Paper7.DenseGridPrice.Indexed
#print axioms Paper7.DenseGridPrice.Indexed.ticket_size
