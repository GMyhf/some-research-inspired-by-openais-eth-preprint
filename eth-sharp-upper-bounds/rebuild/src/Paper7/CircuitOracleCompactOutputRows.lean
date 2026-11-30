import Paper7.CircuitOracleCompactCellOutput

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactMemory PermissionUniversalPascal Gates Counter.MarkScan

def reverseCol (N j : Term k):=((width N).minus (.constant 1)).minus j
def pos_ (r : Term k):=r.minus (.constant 4)
def oldSize (b : Term k):=(b.times (.constant 3)).plus (.constant 1)
def packed (p : Term k):=(inc p).times (.constant 3)
def bodySlot (N r j b g u : Term k):Slot k:=
  let p:=pos_ r
  within N (packed p) (within p (oldSize b) (entry N p b g u j (reverseCol N j)))
def rowSlot (N r j b g u : Term k):Slot k:=
  let d:=reverseCol N j
  branch r (.constant 0) (common N u g d (.fixed true))
    (branch r (.constant 1) (singleton_ j (.fixed false))
    (branch r (.constant 2) (common N u g d ((publicWord N u).bit d))
    (branch r (.constant 3) (common N u g d ((publicWord N g).bit d)) (bodySlot N r j b g u))))

def originalSlot (N r j : Term k):Slot k:=
  let chosen_:=rowSlot N.up.up.up r.up.up.up j.up.up.up (index_ k).up.up (index_ (k+1)).up (index_ (k+2))
  ⟨frame N chosen_.mask,frame N chosen_.data⟩

def record (c : Circuit w) (W r j : ℕ):Option Bool:=
  let B:=CircuitEncoding.Code.width w c.gates
  let u:=(names c).length
  let b:=CircuitEncoding.Code.width u c.gates
  let d:=W-1-j
  if r=0 then if d<b then some true else none
  else if r=1 then if j=0 then some false else none
  else if r=2 then if d<b then some (u.testBit d) else none
  else if r=3 then if d<b then some (c.gates.testBit d) else none
  else let p:=r-4
       if hp:p<(entries c).length then if 3*B+1≤p then
         observed b (entries c)[p] j d (CompactFile.rename (names c) (CompactWords.num (memory (entries c)) p B)) else none
       else none

theorem row_value (c : Circuit w) (N r j b g u : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:InputState c (N.eval v) m) (realSize:N.eval v=3*(entries c).length) (bb:b.eval v=CircuitEncoding.Code.width w c.gates)
    (gg:g.eval v=c.gates) (uu:u.eval v=(names c).length):
    (rowSlot N r j b g u).see v m=record c (bits (N.eval v)) (r.eval v) (j.eval v):=by
  let W:=bits (N.eval v)
  let d:=reverseCol N j
  let p:=pos_ r
  have lo:d.eval v=W-1-j.eval v:=by change ((width N).eval v-1)-j.eval v=_;rw [(layout N v).2.2.2.1]
  have ds:d.eval v≤W:=by rw [lo];omega
  obtain ⟨_,gw,uw⟩:=H.bounds
  have gn:g.eval v≤N.eval v:=gg ▸ gw
  have un:u.eval v≤N.eval v:=uu ▸ uw
  have G:=public_value H.memory_ g d (by unfold bits;omega) ds
  have U:=public_value H.memory_ u d (by unfold bits;omega) ds
  have off:p.eval v=r.eval v-4:=rfl
  have span_:(oldSize b).eval v=3*(b.eval v)+1:=by simp [oldSize,Term.plus,Term.eval,Bin.eval,Term.times_value,Nat.mul_comm]
  have full:(packed p).eval v≤N.eval v↔p.eval v<(entries c).length:=by rw [packed,Term.times_value,inc_eval,realSize];change (p.eval v+1)*3≤_↔_;omega
  change (branch r (.constant 0) (common N u g d (.fixed true))
    (branch r (.constant 1) (singleton_ j (.fixed false))
    (branch r (.constant 2) (common N u g d ((publicWord N u).bit d))
    (branch r (.constant 3) (common N u g d ((publicWord N g).bit d)) (bodySlot N r j b g u))))).see v m=_
  simp only [see_branch,Term.eval,common_value H.memory_ u g d _ un gn,see_single,Formula.value,Formula.tree,Expr.value] 
  change (if r.eval v=0 then (if d.eval v<_ then some true else none) else
    if r.eval v=1 then (if j.eval v=0 then some false else none) else
    if r.eval v=2 then (if d.eval v<_ then some (((publicWord N u).bit d).value v m) else none) else
    if r.eval v=3 then (if d.eval v<_ then some (((publicWord N g).bit d).value v m) else none) else _) = _
  rw [U,G,lo,uu,gg]
  by_cases z:r.eval v=0
  · simp only [record,z,if_true,W]
  by_cases one:r.eval v=1
  · simp only [record,one,if_false,if_true,W,Nat.one_ne_zero]
  by_cases two:r.eval v=2
  · simp only [record,two,if_false,if_true,W,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide]
  by_cases three:r.eval v=3
  · simp only [record,three,if_false,if_true,W,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,show (3:ℕ)≠2 by decide]
  simp only [record,z,one,two,three,if_false,bodySlot,see_within]
  change (if (packed p).eval v≤N.eval v then (if (oldSize b).eval v≤p.eval v then (entry N p b g u j d).see v m else none) else none)=_
  by_cases good:p.eval v<(entries c).length
  · rw [if_pos (full.mpr good),dif_pos (off ▸ good),span_,bb]
    by_cases live_:3*CircuitEncoding.Code.width w c.gates+1≤p.eval v
    · rw [if_pos live_,if_pos (off ▸ live_),entry_value c N p b g u j d v m H bb gg uu good ds,lo,bb];rfl
    · rw [if_neg live_,if_neg (off ▸ live_)]
  · rw [if_neg (fun ht=>good (full.mp ht)),dif_neg (off ▸ good)]

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.row_value




