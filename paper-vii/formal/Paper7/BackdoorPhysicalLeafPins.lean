import Paper7.BackdoorPhysicalLeafSamples
import Paper7.BackdoorPhysicalCandidate
import Paper7.CircuitBlocksBoundaryRankBank

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
open Explicit Explicit.Scan Explicit.Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation CircuitLanguages.Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

structure Layout (k:ℕ) where
  N:Term k
  R:Term k
  S:Term k
  terms:Term k
  owners:Term k
  mask:Term k
  fixed_:Term k
  book:Term k

def Layout.up (l:Layout k):Layout (k+1):=⟨l.N.up,l.R.up,l.S.up,l.terms.up,l.owners.up,l.mask.up,l.fixed_.up,l.book.up⟩
structure Seen (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (L:Input n r) (B z:Support n):Prop where
  N:l.N.eval v=n
  R:l.R.eval v=r
  S:l.S.eval v=(occurrences L).length
  termRoom:l.terms.eval v+(occurrences L).length*n≤cap
  ownRoom:l.owners.eval v+(occurrences L).length*r≤cap
  maskRoom:l.mask.eval v+n≤cap
  fixedRoom:l.fixed_.eval v+n≤cap
  rankRoom:l.book.eval v+(n+1)*(n+1)≤cap
  terms:Board m (l.terms.eval v) (occurrences L).length n (Data.incidence L)
  owners:Board m (l.owners.eval v) (occurrences L).length r (Original.owner L)
  mask:Line m (l.mask.eval v) n (memAt B)
  fixed_:Line m (l.fixed_.eval v) n (memAt z)
  rank:RankBoard m (l.book.eval v) n (memAt Bᶜ)

theorem Seen.up {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (i:ℕ):Seen l.up (extend v i) m cap L B z:=by
  constructor <;>simp only [Layout.up,Term.lifted] <;>solve_by_elim [s.N,s.R,s.S,s.termRoom,s.ownRoom,s.maskRoom,s.fixedRoom,s.rankRoom,s.terms,s.owners,s.mask,s.fixed_,s.rank]

theorem Seen.keep {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (same:agree cap y m):Seen l v y cap L B z:=
  ⟨s.N,s.R,s.S,s.termRoom,s.ownRoom,s.maskRoom,s.fixedRoom,s.rankRoom,s.terms.retain s.termRoom same,s.owners.retain s.ownRoom same,
    s.mask.keep s.maskRoom same,s.fixed_.keep s.fixedRoom same,s.rank.retain s.rankRoom same⟩

def pointBit (l:Layout k) (i a b:Term k):Formula k:=
  let w:=l.N.plus (.constant 1)
  choose (lineBit l.mask i) (lineBit l.fixed_ i) (binary Bool.xor (cell l.book w i a) (cell l.book w i b))

theorem point_read {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (i a b:Term k) (hi:i.eval v<n)
    (ha:a.eval v≤n) (hb:b.eval v≤n):(pointBit l i a b).Yields v m cap (valueAt B z (a.eval v) (b.eval v) (i.eval v)):=by
  let f:=memAt Bᶜ;let num:=CompactRank.count f (i.eval v);let w:=l.N.plus (.constant 1)
  have wd:w.eval v=n+1:=congrArg (·+1) s.N
  have rd (a:Term k) (h:a.eval v≤n):(cell l.book w i a).Yields v m cap (decide (num=a.eval v)):=by
    exact at_cell l.book w i a v m cap _ (n+1) (n+1) _ _ _ rfl wd rfl rfl (by omega) (by omega) s.rankRoom s.rank
  have raw:=choose_yields _ _ _ (line_at l.mask i v m n cap (memAt B) s.maskRoom hi s.mask)
    (line_at l.fixed_ i v m n cap (memAt z) s.fixedRoom hi s.fixed_) (binary_results Bool.xor _ _ (rd a ha) (rd b hb))
  apply And.intro raw.1;apply raw.2.trans
  simp only [valueAt,RankReduction.Physical.GateQueries.light,num,f,eq_comm]

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins.point_read
