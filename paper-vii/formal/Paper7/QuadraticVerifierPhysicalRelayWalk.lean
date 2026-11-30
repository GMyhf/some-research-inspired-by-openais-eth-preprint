import Paper7.QuadraticVerifierPhysicalRelayTape

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
open WordSimulation.MultiTape
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def writing (c : Mode) (pre : List Event) (k : ℤ):Image:=⟨c,2*(pre.length:ℤ)+k,positions pre,contents pre,true⟩
def returning (c : Mode) (all_ pre : List Event) (k : ℤ):Image:=⟨c,2*(pre.length:ℤ)-1+k,positions pre,contents all_,true⟩
def start:Image:=⟨.start,0,positions [],contents [],false⟩

theorem launch (xs : List Event):Travel xs start (writing .front [] 0) 1:=by
  have go:=one xs start begin_ rfl (by simp [start,positions,extract])
  convert go using 1

theorem walking (xs : List Event) (s : Image) (c : Mode) (delta : Fin 3)
    (go:rule s.mode (occupied xs s.at_) (signal xs s.at_)=some (walk c delta)):
    Travel xs s {s with mode:=c,at_:=s.at_+displacement delta} 1:=by
  have one_:=one xs s (walk c delta) go (by simp [walk])
  have image:next s (walk c delta)={s with mode:=c,at_:=s.at_+displacement delta}:=by
    cases s;simp [next,walk,displacement];rfl
  rwa [image] at one_

theorem forward_step (pre rest : List Event) (e : Event):
    Travel (pre++e::rest) (writing .front pre 0) (writing .front (pre++[e]) 0) 2:=by
  let xs:=pre++e::rest;let A:=writing .front pre 0;let B:=writing (.frontBit (first e)) pre 1
  have readings_:=readings pre rest e
  have pos:A.at_=(2*pre.length:ℕ):=by simp [A,writing]
  have pos':B.at_=(2*pre.length+1:ℕ):=by simp [B,writing]
  have w:=walking xs A (.frontBit (first e)) 2 (by
    change (if occupied xs A.at_ then some (walk (.frontBit (signal xs A.at_)) 2) else _)=_
    rw [pos,readings_.1.1,readings_.1.2];rfl)
  have same:{A with mode:=Mode.frontBit (first e),at_:=A.at_+displacement 2}=B:=by simp [A,B,writing,displacement]
  rw [same] at w
  have move:=one xs B (forward e) (by
    change some (forward (event (first e) (signal xs B.at_)))=_
    rw [pos',readings_.2.2,decode]) (by simp [forward])
  have add_:next B (forward e)=writing .front (pre++[e]) 0:=by
    apply Image.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,?_,updated ..,rfl⟩
    · simp [B,writing,forward,displacement];omega
    · funext i;rw [ahead];by_cases h:i=port e <;>simp [B,forward,writing,h,displacement]
  rw [add_] at move;exact @trans xs A B (writing .front (pre++[e]) 0) 1 1 w move

theorem backward_step (pre rest : List Event) (e : Event):let xs:=pre++e::rest
    Travel xs (returning .back xs (pre++[e]) 0) (returning .back xs pre 0) 2:=by
  let xs:=pre++e::rest;let A:=returning .back xs (pre++[e]) 0;let B:=returning (.backBit (second e)) xs pre 1
  have reads:=readings pre rest e
  have pos:A.at_=(2*pre.length+1:ℕ):=by simp [A,returning];omega
  have pos':B.at_=(2*pre.length:ℕ):=by simp [B,returning]
  have w:=walking xs A (.backBit (second e)) 0 (by
    change (if occupied xs A.at_ then some (walk (.backBit (signal xs A.at_)) 0) else none)=_
    rw [pos,reads.2.1,reads.2.2];rfl)
  let B':={A with mode:=Mode.backBit (second e),at_:=B.at_}
  have moves:{A with mode:=Mode.backBit (second e),at_:=A.at_+displacement 0}=B':=by
    have hit:A.at_+displacement 0=B.at_:=by rw [pos,pos'];simp [displacement]
    simp only [B',hit]
  rw [moves] at w
  have retire:=one xs B' (backward e) (by change some (backward (event (signal xs B.at_) (second e)))=_;rw [pos',reads.1.2,decode]) (by simp [backward])
  have old:next B' (backward e)=returning .back xs pre 0:=by
    apply Image.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,?_,rfl,rfl⟩
    · simp [B',B,returning,backward,displacement];omega
    · funext i
      change positions (pre++[e]) i+displacement (if i=port e then 0 else 1)=positions pre i
      rw [ahead];by_cases h:i=port e <;>simp [h,displacement]
  rw [old] at retire;exact @trans xs A B' (returning .back xs pre 0) 1 1 w retire

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader.backward_step

