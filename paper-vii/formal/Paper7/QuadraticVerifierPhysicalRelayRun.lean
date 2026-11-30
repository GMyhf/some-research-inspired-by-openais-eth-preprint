import Paper7.QuadraticVerifierPhysicalRelayWalk

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
open WordSimulation.MultiTape

theorem collect (pre rest : List Event):Travel (pre++rest) (writing .front pre 0) (writing .front (pre++rest) 0) (2*rest.length):=by
  induction rest generalizing pre with
  | nil=>simp [Travel,run]
  | cons e es ih=>
    have first_:=forward_step pre es e
    have rest_:=ih (pre++[e])
    simp only [List.append_assoc,List.singleton_append] at rest_
    have result:=trans first_ rest_
    simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm (2*es.length)] using result

theorem reverse_scan (pre rest : List Event):let xs:=pre++rest
    Travel xs (returning .back xs pre 0) (returning .back xs [] 0) (2*pre.length):=by
  induction pre using List.reverseRecOn generalizing rest with
  | nil=>rfl
  | append_singleton pre e ih=>
    have a:=backward_step pre rest e
    have b:=ih (e::rest)
    have done_:=trans a b
    simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,Nat.mul_succ,Nat.add_comm (2*pre.length)] using done_

theorem turn (xs : List Event):Travel xs (writing .front xs 0) (returning .back xs xs 0) 1:=by
  let A:=writing .front xs 0
  have pos:A.at_=(2*xs.length:ℕ):=by simp [A,writing]
  have step_:=walking xs A .back 0 (by change (if occupied xs A.at_ then _ else _)=_;rw [pos,eof];rfl)
  have eq:{A with mode:=Mode.back,at_:=A.at_+displacement 0}=returning .back xs xs 0:=by simp [A,writing,returning,displacement];omega
  rwa [eq] at step_

def end_ (xs : List Event):=returning .back xs [] 0
def cost (xs : List Event):=4*xs.length+2
theorem executes (xs : List Event):run hardware (frame xs start) (cost xs)=frame xs (end_ xs) ∧
    hardware.table.get (code (read (frame xs (end_ xs))))=none:=by
  have f:=collect [] xs;rw [List.nil_append] at f
  have b:=reverse_scan xs [];rw [List.append_nil] at b
  have all_:=trans (trans (trans (launch xs) f) (turn xs)) b
  have ticks:1+2*xs.length+1+2*xs.length=cost xs:=by dsimp [cost];omega
  rw [ticks] at all_
  refine ⟨all_,?_⟩;rw [fetched];change (rule .back (occupied xs (-1)) _).map _=none
  rw [bof];rfl

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader.executes

