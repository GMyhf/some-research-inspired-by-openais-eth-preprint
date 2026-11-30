import Paper7.WordMultiTapeCuboidMemory
import Paper7.WordMultiTapeFormulaYield

/-! Count the marked dictionary representatives along the real file.
Row t contains exactly one true column, the number of marks in the
first t positions. The fixed Boolean row program realizes the entire
table and preserves the original flag bank. -/
namespace Paper7.CircuitLanguages.Relativized.CompactRank
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid

def count (f : ℕ→Bool):ℕ→ℕ | 0=>0 | t+1=>count f t+(f t).toNat
def model (raw : ℤ→Bool) (base n : ℕ) (f : ℕ→Bool):=
  Cuboid.view raw base 1 (n+1) (fun t _ j=>decide (count f t=j))
def addr (base n t j : Term k):=operand base (.constant 1) (n.plus (.constant 1)) t (.constant 0) j
theorem address (base n t j : Term k) (v : Fin k→ℕ):
    (addr base n t j).eval v=index (base.eval v) 1 (n.eval v+1) (t.eval v) 0 (j.eval v):=by
  rw [addr,operand_value];rfl
def pred_ (a : Term k):=a.minus (.constant 1)
def formula (flags base n t j : Term k):Formula k:=
  .branch t (.constant 0) (.branch j (.constant 0) (.fixed true) (.fixed false))
    (Formula.choose (.bit (flags.plus (pred_ t)))
      (.branch j (.constant 0) (.fixed false) (.bit (addr base n (pred_ t) (pred_ j))))
      (.bit (addr base n (pred_ t) j)))

theorem result (flags b n t j : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (f : ℕ→Bool)
    (low:flags.eval v+n.eval v≤b.eval v) (src:∀i<n.eval v,raw (flags.eval v+i:ℕ)=f i)
    (ht:t.eval v≤n.eval v) (hj:j.eval v≤n.eval v):
    (formula flags b n t j).Yields v (model raw (b.eval v) (n.eval v) f)
      (index (b.eval v) 1 (n.eval v+1) (t.eval v) 0 (j.eval v)) (decide (count f (t.eval v)=j.eval v)):=by
  let B:=b.eval v
  let N:=n.eval v
  let q:=j.eval v
  let tick:=t.eval v
  let dst:=index B 1 (N+1) tick 0 q
  let m:=model raw B N f
  have unit (u h : ℕ) (hj:h<N+1):m (index B 1 (N+1) u 0 h)=decide (count f u=h):=Cuboid.view_cell _ _ _ _ _ _ _ _ (by decide) hj
  apply Formula.branch_yields
  · intro z
    change tick=0 at z
    apply Formula.branch_yields
    · intro eq_;change q=0 at eq_
      change (Formula.fixed true).Yields v m dst (decide (count f tick=q))
      rw [z,eq_];exact Formula.fixed_yields ..
    · intro ne;change q≠0 at ne
      change (Formula.fixed false).Yields v m dst (decide (count f tick=q))
      simp only [z,count,show (0=q)=False by simp [Ne.symm ne],decide_false]
      exact Formula.fixed_yields ..
  · intro nz
    change tick≠0 at nz
    let u:=tick-1
    have next:u+1=tick:=by dsimp [u];omega
    have un:u<N:=by change tick≤N at ht;omega
    have key:(Formula.bit (flags.plus (pred_ t))).Yields v m dst (f u):=by
      apply Formula.bit_yields
      · change flags.eval v+u<dst
        dsimp [dst,index];change flags.eval v+N≤B at low;omega
      · change m (flags.eval v+u:ℕ)=_
        exact ((Cuboid.view_before raw B 1 (N+1) _ _ (by change flags.eval v+N≤B at low;omega)).symm.trans (src u un))
    have previous (v' : Term k) (fit:v'.eval v≤N):
        (Formula.bit (addr b n (pred_ t) v')).Yields v m dst (decide (count f u=v'.eval v)):=by
      apply Formula.bit_yields
      · rw [address];change index B 1 (N+1) u 0 (v'.eval v) < index B 1 (N+1) tick 0 q
        rw [←next];exact before_next _ _ _ _ _ _ _ _ (by decide) (by omega)
      · rw [address];exact unit u (v'.eval v) (by omega)
    let D:=decide (0<q ∧ count f u=q-1)
    have yes:(Formula.branch j (.constant 0) (.fixed false) (.bit (addr b n (pred_ t) (pred_ j)))).Yields v m dst D:=by
      apply Formula.branch_yields
      · intro jz;change q=0 at jz;unfold D;rw [jz];exact Formula.fixed_yields ..
      · intro jnz;change q≠0 at jnz
        have non:0<q:=Nat.pos_of_ne_zero jnz
        simpa only [D,non,true_and] using previous (pred_ j) ((Nat.sub_le q 1).trans hj)
    have no:=previous j hj
    have res:=Formula.choose_yields _ _ _ key yes no
    have eq:(if f u then D else decide (count f u=q))=decide (count f tick=q):=by
      rw [←next,count];cases f u <;>simp only [D,Bool.false_eq_true,if_false,if_true,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,Nat.add_one]
      omega
    exact eq ▸ res

end Paper7.CircuitLanguages.Relativized.CompactRank
#print axioms Paper7.CircuitLanguages.Relativized.CompactRank.result


