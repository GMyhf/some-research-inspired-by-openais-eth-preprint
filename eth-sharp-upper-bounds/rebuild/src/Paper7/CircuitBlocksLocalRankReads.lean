import Paper7.CircuitBlocksLocalPick
import Paper7.CircuitBlocksBoundaryRankBank

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source NativeBinary CircuitLanguages.Relativized CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def Line (m:ℤ→Bool) (a n:ℕ) (f:ℕ→Bool):Prop:=∀i<n,m (a+i:ℕ)=f i
theorem Line.keep {m old:ℤ→Bool} {a n lim:ℕ} {f:ℕ→Bool} (known:Line old a n f) (fits:a+n≤lim) (same:agree lim m old):Line m a n f:=
  fun i hi=>(same _ (by omega)).trans (known i hi)

def lineWrite (N A:Term k) (f:Formula (k+1)):Family k:=.each N (f.source (A.up.plus (last k)))
theorem line_result (N A:Term k) (f:Formula (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (data_:ℕ→Bool)
    (draw:∀i<N.eval v,f.Yields (CounterCode.Stmt.Emitter.extend v i) m (A.eval v) (data_ i)):
    let out:=rows 0 m ((lineWrite N A f).rows v);Line out (A.eval v) (N.eval v) data_ ∧ agree (A.eval v) out m:=by
  let dst:=A.up.plus (last k);let step:=f.source dst
  have grid:=batch N step v m (A.eval v) 1 (fun i _=>data_ i) (by
    intro i hi old kept;let e:=CounterCode.Stmt.Emitter.extend v i
    have at_:dst.eval e=A.eval v+i:=by change A.up.eval e+(last k).eval e=_;rw [Term.lifted,last_value]
    have site:=draw i hi;obtain ⟨value,keep⟩:=ResidueVerdict.formula (A.eval v) f dst e m site.1 (by rw [at_];omega) old kept
    rw [site.2,at_] at value;rw [at_] at keep
    refine ⟨?_,?_⟩
    · intro j hj;have eq:j=0:=by omega
      simpa only [eq,Nat.mul_one,Nat.add_zero] using value
    · simpa only [Nat.mul_one] using keep)
  exact ⟨fun i hi=>by simpa only [Nat.mul_one,Nat.add_zero] using grid.1 i hi 0 (by decide),grid.2⟩

def lineBit (a i:Term k):Formula k:=.bit (a.plus i)
theorem line_at (a i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (n dst:ℕ) (f:ℕ→Bool)
    (fit:a.eval v+n≤dst) (ix:i.eval v<n) (known:Line m (a.eval v) n f):
    (lineBit a i).Yields v m dst (f (i.eval v)):=bit_yields _ _ _ (by change a.eval v+i.eval v<dst;omega) (known _ ix)


def selectBit (n flags rk source i:Term k):Formula k:=
  let stride:=n.plus (.constant 1)
  let look:=Formula.any n (binary (· && ·) (cell rk.up stride.up i.up (last k)) (lineBit source.up (last k)))
  binary (· && ·) (lineBit flags i) look

theorem select_value (n flags rk source i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst N:ℕ)
    (f:ℕ→Bool) (Y:Fin (CompactRank.count f N)→Bool) (a:Fin N)
    (sz:n.eval v=N) (idx:i.eval v=a.val) (low:flags.eval v+N≤dst) (table_:rk.eval v+(N+1)*(N+1)≤dst)
    (space:source.eval v+N≤dst) (seen:Line m (flags.eval v) N f) (book:RankBoard m (rk.eval v) N f)
    (bits:∀j:Fin (CompactRank.count f N),m (source.eval v+j.val:ℕ)=Y j):
    (selectBit n flags rk source i).Yields v m dst (pick f N Y a):=by
  let c:=CompactRank.count f a.val;let q:=fun k:ℕ=>decide (c=k) && m (source.eval v+k:ℕ)
  let stride:=n.plus (.constant 1)
  let F:=binary (· && ·) (cell rk.up stride.up i.up (last k)) (lineBit source.up (last k))
  have ar:stride.eval v=N+1:=congrArg (·+1) sz
  have left_:=line_at flags i v m N dst f low (by rw [idx];exact a.isLt) seen
  have right_:=any_results n F v m dst q (by
    intro j hj;let e:=CounterCode.Stmt.Emitter.extend v j
    have rank:=at_cell rk.up stride.up i.up (last k) e m dst _ _ _ _ _
      (fun l z=>decide (CompactRank.count f l=z)) (Term.lifted ..) ((Term.lifted ..).trans ar) ((Term.lifted ..).trans idx) (last_value ..)
      (by have:=a.isLt;omega) (by omega) table_ book
    have val_:(lineBit source.up (last k)).Yields e m dst (m (source.eval v+j:ℕ)):=by
      apply bit_yields
      · change source.up.eval e+(last k).eval e<dst;rw [Term.lifted,last_value];omega
      · change m (source.up.eval e+(last k).eval e:ℕ)=_;rw [Term.lifted,last_value]
    exact binary_results _ _ _ rank val_)
  have result:=binary_results (· && ·) _ _ left_ right_;rw [idx,sz] at result
  have actual:(f a.val && (List.range N).any q)=pick f N Y a:=by
    by_cases on_:f a.val=true
    · let j:=Ordinal.rank f N ⟨a,on_⟩;have cap:c<N:=(Ordinal.strict_on f a.isLt on_).trans_le (Ordinal.bound f N)
      rw [on_,Bool.true_and,pick,dif_pos on_,←bits j]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_range,q,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨t,_,rfl,h⟩;exact h
      · intro h;exact ⟨c,cap,rfl,h⟩
    · have z:=Bool.eq_false_iff.mpr on_;rw [z,Bool.false_and,pick,dif_neg on_]
  rw [←actual];exact result

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.select_value

