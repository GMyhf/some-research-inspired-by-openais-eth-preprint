import Paper7.QuantumDyadicDistribution

/-! Enumerate genuine independent coin strings by appending the two
possible next flips. Their physical binary interval indices, in order,
are exactly 0 through 2^t-1. Each early decision is billed once per
extending finite string. -/
namespace Paper7.QuantumDyadic
open QuantumSurd
def coins:ℕ→List (List Bool)
  | 0=>[[]]
  | t+1=>(coins t).flatMap (fun w=>[w++[false],w++[true]])
theorem lengths (t:ℕ) {w:List Bool} (hw:w∈coins t):w.length=t:=by
  induction t generalizing w with
  | zero=>simpa [coins] using hw
  | succ t ih=>obtain ⟨u,hu,h⟩:=List.mem_flatMap.mp hw;simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl <;>simp [ih hu]
theorem ordinal (j:ℕ) (w:List Bool) (b:Bool):extendIndex j (w++[b])=2*extendIndex j w+b.toNat:=by rw [extendIndex,List.foldl_append];rfl
theorem pairs (m:ℕ):(List.range m).flatMap (fun j=>[2*j,2*j+1])=List.range (2*m):=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.mul_succ,show 2*m+2=(2*m+1)+1 by omega,List.range_succ,List.range_succ];simp
theorem ordinals (t:ℕ):(coins t).map (extendIndex 0)=List.range (2^t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [coins,List.map_flatMap]
    calc
      _=((coins t).map (extendIndex 0)).flatMap (fun j=>[2*j,2*j+1]):=by
        rw [List.flatMap_map];apply List.flatMap_congr;intro a _;simp [ordinal]
      _=_:=by rw [ih,pairs,pow_succ,Nat.mul_comm]
theorem total (t:ℕ):(coins t).length=2^t:=by simpa using congrArg List.length (ordinals t)
theorem decisions (p a:Pair) (pos:0<value p) (t:ℕ):
    (coins t).map (walk p a 0 0)=(List.range (2^t)).map (cell p a t):=by
  rw [←ordinals,List.map_map];apply List.map_congr_left;intro w hw
  rw [same _ _ _ _ pos,lengths t hw,Nat.zero_add];rfl
theorem counts {A:Type} (xs:List A) (h:xs.Nodup) (p:A→Bool) [DecidableEq A]:
    (xs.filter p).length=(xs.toFinset.filter (fun a=>p a=true)).card:=by
  rw [←List.toFinset_filter,List.toFinset_card_of_nodup (h.filter _)]
theorem range_fin (n:ℕ):(List.range n).toFinset=Finset.range n:=by ext;simp
theorem undecided (p a:Pair) (pos:0<value p) (t:ℕ):
    (((coins t).map (walk p a 0 0)).filter (fun z=>z==.more)).length≤1:=by
  rw [decisions _ _ pos,List.filter_map,List.length_map,counts _ List.nodup_range]
  simpa [range_fin] using tail p a t pos
theorem accepted (p a:Pair) (pos:0<value p) (lo:0≤value a) (hi:value a≤value p) (t:ℕ):
    (((coins t).map (walk p a 0 0)).filter (fun z=>z==.zero)).length=⌊2^t*(value a/value p)⌋₊:=by
  rw [decisions _ _ pos,List.filter_map,List.length_map,counts _ List.nodup_range]
  simpa [mass,range_fin] using counted p a pos lo hi t
#print axioms accepted
#print axioms undecided
end Paper7.QuantumDyadic
