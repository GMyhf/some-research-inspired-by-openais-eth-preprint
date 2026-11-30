import ClauseTannerDimensions
import ClauseTannerLaunch

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl.Files
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open ETHSharpOuter.BinaryCodeParams
open SharpUpper.Canonical (Rows source)

abbrev TannerLeaf := {a : Nat × Rows // 0<a.1 ∧ 0<a.2.length}
def leafWire (s : TannerLeaf) := source s.val.1 s.val.2
def TannerLeaf.m (s : TannerLeaf) := s.val.2.length
def TannerLeaf.B (k : Nat) (s : TannerLeaf) := certifiedB k s.val.1

private theorem positive_cert (k n : Nat) : 0<certifiedB k n := by
  unfold certifiedB occurrenceCap
  positivity

theorem measured_tanner (k : Nat) :
    Prints leafWire (fun s=>tannerMetadata s.m (s.B k)) := by
  have m : Prints leafWire (fun s=>tally s.m) :=
    SharpUpper.Canonical.Physical.CPCursor.prints_dimensions_and_body.second.first.reindex
      (fun s : TannerLeaf=>s.val)
  have B : Prints leafWire (fun s=>tally (s.B k)) :=
    (actual_canonical_B k).reindex
      (fun s : TannerLeaf=>(⟨s.val,s.property.1⟩ :
          {a : Nat×Rows // 0<a.1}))
  exact actual_tanner_metadata leafWire TannerLeaf.m (TannerLeaf.B k) (fun s=>s.property.2)
    (fun s=>positive_cert k s.val.1) m B

private theorem mul {α : Type} {u : α→Word} (x y : α→Nat)
    (P : Prints u (fun s=>tally (x s))) (Q : Prints u (fun s=>tally (y s))) :
    Prints u (fun s=>tally (x s*y s)) := by
  have p : Prints u (fun s=>tally (((Term.var 0).times (.var 1) : Term 2).eval (![x s,y s]))) := by
    apply term u (by decide : 2≤252) (fun s=>![x s,y s]) _ ((Term.var 0 : Term 2).times (.var 1))
    intro j
    fin_cases j
    · exact P
    · exact Q
  exact p.congr (fun s=>by rw [Term.times_value]; rfl)

def graphMeta (k : Nat) (s : TannerLeaf) : Nat × Word :=
  (degree s.m (s.B k)*dimension s.m (s.B k),pair (tannerMetadata s.m (s.B k)) (leafWire s))

def localMeta (k : Nat) (s : TannerLeaf) : Nat × Word :=
  (localRows s.m (s.B k)*degree s.m (s.B k),pair (tannerMetadata s.m (s.B k)) (leafWire s))

theorem actual_graph_launch (k : Nat) :
    Prints leafWire (fun s=>(rankSeed (graphMeta k s)).encode) := by
  have x := measured_tanner k
  have bp := mul (fun s : TannerLeaf=>degree s.m (s.B k))
    (fun s=>dimension s.m (s.B k)) x.second.first x.second.second.first
  have initial : Prints leafWire (fun s=>tannerInput (graphMeta k s)) :=
    bp.both (x.both (copy _))
  exact initial.then_ (actual_rank_seed.reindex (graphMeta k))

theorem actual_local_launch (k : Nat) :
    Prints leafWire (fun s=>(rankSeed (localMeta k s)).encode) := by
  have x := measured_tanner k
  have bp := mul (fun s : TannerLeaf=>localRows s.m (s.B k))
    (fun s=>degree s.m (s.B k)) x.second.second.second.first x.second.first
  have initial : Prints leafWire (fun s=>tannerInput (localMeta k s)) :=
    bp.both (x.both (copy _))
  exact initial.then_ (actual_rank_seed.reindex (localMeta k))

#print axioms measured_tanner
#print axioms actual_graph_launch
#print axioms actual_local_launch
end SharpETH.GeneralSender.ClauseBank

