import Paper7.NativeBarrierHardPinDFS
namespace Paper7.NativeHardPins.Choices

/-- Sibling calls share their live primary-input bank. Only the slot
named in the current frame is saved and subsequently restored. -/
def traverse (W:ℕ) (leaf:RAM.Bank→Bool×ℕ):(xs:List (Fin w))→RAM.Bank→Scan×RAM.Bank
  | [],m=>(let z:=leaf m;⟨BitStream.low W z.1.toNat [],z.2+4*W+2,1⟩,m)
  | i::xs,m=>
    let b:=m i.val
    let l:=traverse W leaf xs (RAM.store m i.val false)
    let r:=traverse W leaf xs (RAM.store l.2 i.val true)
    let sum:=BitStream.runRipple W l.1.result r.1.result false []
    (⟨sum.tape,l.1.steps+r.1.steps+sum.reads+sum.writes+sum.gates+8,l.1.leaves+r.1.leaves⟩,
      RAM.store r.2 i.val b)

theorem overwrite (m:RAM.Bank) (i:ℕ) (a b:Bool):RAM.store (RAM.store m i a) i b=RAM.store m i b:=by
  funext j;by_cases e:j=i <;>simp [RAM.store,e]
theorem restore (m:RAM.Bank) (i:ℕ):RAM.store m i (m i)=m:=by funext j;by_cases e:j=i <;>simp [RAM.store,e]
theorem executed (W:ℕ) (leaf:RAM.Bank→Bool×ℕ) (xs:List (Fin w)) (m:RAM.Bank):
    traverse W leaf xs m=(run W leaf xs m,m):=by
  induction xs generalizing m with
  | nil=>rfl
  | cons i xs ih=>simp only [traverse,ih,overwrite,restore,run]

/-- The primary range remains readable even when the scratch cells
initially hold results of an earlier assignment. -/
theorem old_input (ds:List RAM.Gate) (start:ℕ) (m:RAM.Bank) (i:ℕ) (before:i<start):
    (RAM.execute start m ds).1 i=m i:=by
  induction ds generalizing start m with
  | nil=>rfl
  | cons d ds ih=>
    change (RAM.execute (start+1) (d.act start m).1 ds).1 i=m i
    rw [ih (start+1) _ (by omega)]
    change (if i=start then _ else m i)=m i;rw [if_neg (Nat.ne_of_lt before)]

def stack (W:ℕ):ℕ→ℕ
  | 0=>2*W+4
  | d+1=>stack W d+(2*W+8)
theorem stack_size (W d:ℕ):stack W d≤(d+1)*(2*W+8):=by
  induction d with|zero=>simp [stack]|succ d ih=>rw [stack,Nat.succ_mul (d+1) (2*W+8)];exact Nat.add_le_add_right ih _

end Paper7.NativeHardPins.Choices
#print axioms Paper7.NativeHardPins.Choices.executed
#print axioms Paper7.NativeHardPins.Choices.old_input

