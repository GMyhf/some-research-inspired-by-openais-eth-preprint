import NativeRawLayout
import NativeGraphDim
import Paper7.NativeDfsRootFrame

namespace SharpETH.Compact.NativeBucket.Width.RawMenu
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeDfsActive (OriginalGraph)
open NativeGraphTrial (rawEdges)
open NativeBalancedBlock

/-- Declaration/precision policy and the descriptor are passed separately.
Only raw geometry and its edge count are supplied by the measured producer. -/
structure RootInput where
  m : Mode
  s : Nat
  delta : Nat
  p : Nat
  ell : Nat
  descriptor : W

def RootInput.src (u : RootInput) := pair
  (pair (tally u.s) (pair (tally u.delta) (pair (tally u.p) (tally u.ell))))
  (pair u.descriptor (modeJob u.m).src)

def RootInput.graph (u : RootInput) : OriginalGraph :=
  ⟨(Menu.wirePairs u.m.1 u.m.2).length,u.m.1.J,u.m.1.J,
    Menu.left u.m.1 u.m.2,Menu.right u.m.1 u.m.2,(fun _=>false),(fun _=>false),
    u.s,u.delta,u.p,u.ell,u.descriptor⟩

def RootInput.base (u : RootInput) := pair u.src u.graph.graph.raw

theorem physically_framed : Computes RootInput.src (OriginalGraph.source ∘ RootInput.graph) := by
  let c := copy RootInput.src
  have raw : Computes RootInput.src (fun u=>u.graph.graph.raw) :=
    c.second.second.computes.then_ (all_byte_geometry.reindex RootInput.m)
  have start : Computes RootInput.src RootInput.base := c.computes.both raw
  let t := copy RootInput.base
  let J : Prints RootInput.base (fun u=>tally u.m.1.J) := t.first.second.second.first.first
  have size : Computes RootInput.base (fun u=>tally u.m.1.J.size) :=
    J.computes.then_ (reads_dimension.reindex (fun u : RootInput=>u.m.1.J))
  let nums := fun u : RootInput=>![u.m.1.J.size,2]
  let calcSrc := fun u : RootInput => pair (tally u.m.1.J.size) (tally 2)
  have num (i : Fin 2) : Prints calcSrc (fun u=>tally (nums u i)) := by
    fin_cases i
    · exact (copy calcSrc).first
    · exact (copy calcSrc).second
  let fieldWidth := fun u : RootInput=>u.m.1.J.size+u.m.1.J.size+2
  have bytesWidth : Prints calcSrc (fun u=>tally (fieldWidth u)) := by
    open WordSimulation.MultiTape CounterCode.Stmt.Emitter in
    apply (term calcSrc (by decide:2≤252) nums num
      (((Term.var 0).plus (Term.var 0)).plus (Term.var 1))).congr
    intro u
    rfl
  have denom := (size.both (constant RootInput.base (tally 2)).computes).then_ bytesWidth.computes
  let r := fun u : RootInput => CanonicalDegrees.Cutoff.Ratio.mk
    u.graph.graph.raw.length (fieldWidth u) (by dsimp [fieldWidth];omega)
  have edges0 := (t.second.length_.computes.both denom).then_
    (CanonicalDegrees.Cutoff.ratio_computes.reindex r)
  have edges : Computes RootInput.base (fun u=>tally u.graph.E) := by
    apply edges0.congr
    intro u
    change tally (CanonicalDegrees.Cutoff.ceilRatio u.graph.graph.raw.length (fieldWidth u))=_
    have l : u.graph.graph.raw.length=u.graph.E*(fieldWidth u) := NativeGraphTrial.raw_size ..
    rw [l]
    congr 1
    let Q := CanonicalDegrees.Cutoff.ceilRatio (u.graph.E*fieldWidth u) (fieldWidth u)
    have wh : 0<fieldWidth u := (r u).hn
    have h0 : ¬u.graph.E<Q := by
      intro h
      have e := (CanonicalDegrees.Cutoff.ceilRatio_index wh).mp h
      exact (Nat.lt_irrefl _) (by simpa only [Nat.mul_comm] using e)
    have h1 : ¬Q<u.graph.E := by
      intro h
      have e : fieldWidth u*Q < u.graph.E*fieldWidth u := by
        rw [Nat.mul_comm u.graph.E]
        exact Nat.mul_lt_mul_of_pos_left h wh
      exact (Nat.lt_irrefl _) ((CanonicalDegrees.Cutoff.ceilRatio_index wh).mpr e)
    exact le_antisymm (le_of_not_gt h0) (le_of_not_gt h1)
  let pre := fun u : RootInput=>pair (tally u.graph.E) u.src
  have report : Computes RootInput.base pre := edges.both t.first.computes
  let p_ := copy pre
  have pieces (i : Fin 7) : Prints pre (fun u=>tally (u.graph.fields i)) := by
    fin_cases i
    · exact p_.first
    · exact p_.second.second.second.first.first
    · exact p_.second.second.second.first.first
    · exact p_.second.first.first
    · exact p_.second.first.second.first
    · exact p_.second.first.second.second.first
    · exact p_.second.first.second.second.second
  have header := report.then_ (tuple_written pre (fun u=>u.graph.fields) pieces).computes
  exact start.then_ (header.both (t.second.both t.first.second.first).computes)

#print axioms physically_framed
end SharpETH.Compact.NativeBucket.Width.RawMenu