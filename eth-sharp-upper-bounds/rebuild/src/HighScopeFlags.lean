import HighScopeReading
import CanonicalDegreeCutoff

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open Paper7.CircuitLanguages.Preparation
open SharpETH.Compact.ActualTrack
open SharpETH.Compact.CanonicalDegrees.Cutoff
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
set_option autoImplicit false
set_option warningAsError true

/-- Guard a measured physical column index, discarding the one exit tick. -/
theorem bounded_column {α : Type} (w : α→Word) (n : α→ℕ)
    (width : Prints w (fun a=>tally (n a))) (r : α→ℕ→Word)
    (value : Computes (fun p : α × ℕ=>pair (w p.1) (tally p.2)) (fun p=>r p.1 p.2)) :
    Computes (fun a=>limitInput (n a) (w a)) (fun a=>gathered r a (n a)) := by
  let src := fun p : α × ℕ=>pair (w p.1) (tally p.2)
  let p := copy src
  let width' := p.first.then_ (width.reindex (fun p : α × ℕ=>p.1))
  let excess := (width'.both p.second).then_ (difference
    (fun p : α × ℕ=>tally (n p.1)) (fun p=>tally p.2))
  let f := fun a : α=>fun i : ℕ=>if i < n a then r a i else []
  have bit : Computes src (fun p=>f p.1 p.2) := by
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty excess.computes (constant src []).computes value).congr
    intro p
    by_cases h : p.2 < n p.1
    · simp [f,h,tally, show n p.1-p.2 ≠ 0 by omega]
    · simp [f,h,tally, show n p.1-p.2 = 0 by omega]
  apply (gather w n f bit).congr
  intro a
  unfold gathered
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
  simp only [f,lt_irrefl,if_false,List.append_nil]
  apply List.flatMap_congr
  intro i hi
  rw [if_pos (List.mem_range.mp hi)]

structure ScopeJob where
  n : ℕ
  nonzero : 0 < n
  masks : List Word

def ScopeJob.ctx (a : ScopeJob) := pair (tally a.n) (scopesFile a.masks)
def ScopeJob.total (a : ScopeJob) := ((List.range a.n).map (degree a.masks)).sum

theorem degree_total : Computes ScopeJob.ctx (fun a=>tally a.total) := by
  have width : Prints ScopeJob.ctx (fun a=>tally a.n) := (copy ScopeJob.ctx).first
  let R := fun a : ScopeJob=>fun i=>tally (degree a.masks i)
  have unit : Computes (fun p : ScopeJob × ℕ=>pair p.1.ctx (tally p.2))
      (fun p=>R p.1 p.2) := by
    let src := fun p : ScopeJob × ℕ=>pair p.1.ctx (tally p.2)
    let p := copy src
    exact (p.first.second.both p.second).computes.then_ (degree_at.reindex
      (fun p : ScopeJob × ℕ=>(p.1.masks,p.2)))
  let prep := width.both (copy ScopeJob.ctx)
  apply (prep.computes.then_ (bounded_column ScopeJob.ctx ScopeJob.n width R unit)).congr
  intro a
  unfold gathered ScopeJob.total
  induction (List.range a.n) with
  | nil => rfl
  | cons i is ih =>
    change tally (degree a.masks i)++is.flatMap (R a) =
      tally (degree a.masks i + (is.map (degree a.masks)).sum)
    rw [ih]
    exact (List.replicate_add ..).symm

structure CutJob extends ScopeJob where
  k : ℕ

def CutJob.src (a : CutJob) := pair (tally a.k) a.toScopeJob.ctx
def CutJob.cut (a : CutJob) := max 1 (ceilRatio a.toScopeJob.total a.n)*a.k

private theorem actual_cut : Computes CutJob.src (fun a=>tally a.cut) := by
  let src := CutJob.src
  let p := copy src
  let kind := fun a : CutJob=>Ratio.mk a.toScopeJob.total a.n a.nonzero
  have tot := p.second.computes.then_ (degree_total.reindex CutJob.toScopeJob)
  have avg := (tot.both p.second.first.computes).then_ (ratio_computes.reindex kind)
  let mean := fun a : CutJob=>max 1 (ceilRatio a.toScopeJob.total a.n)
  have pos : Computes src (fun a=>tally (mean a)) := by
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty avg (constant src [true]).computes avg).congr
    intro a
    change (if (tally (ceilRatio a.toScopeJob.total a.n)).length=0 then [true]
      else tally (ceilRatio a.toScopeJob.total a.n)) = _
    cases h : ceilRatio a.toScopeJob.total a.n with
    | zero => simp [mean,h,tally]
    | succ d => simp [mean,h,tally]
  let f := fun a : CutJob=>pair (tally (mean a)) (tally a.k)
  let val := fun a : CutJob=> ![mean a,a.k]
  have dims (i : Fin 2) : Prints f (fun a=>tally (val a i)) := by
    fin_cases i
    · exact fst_ _ _
    · exact snd_ _ _
  let mul := term f (by decide : 2 ≤ 252) val dims ((Term.var 0).times (Term.var 1))
  apply ((pos.both p.first.computes).then_ mul.computes).congr
  intro a
  change tally (((Term.var 0).times (Term.var 1)).eval (val a))=_
  rw [Term.times_value]
  rfl

def CutJob.flags (a : CutJob) := (List.range a.n).map (fun v=>decide (a.cut < degree a.masks v))

/-- Derive cutoff and every high flag from the measured n, supplied
measured scheduler scale, and actual scopes, not an external degree list. -/
theorem actual_flags : Computes CutJob.src CutJob.flags := by
  let mid := fun a : CutJob=>pair (tally a.cut) a.toScopeJob.ctx
  have width : Prints mid (fun a=>tally a.n) := (copy mid).second.first
  let R := fun a : CutJob=>fun i=>[decide (a.cut < degree a.masks i)]
  have unit : Computes (fun p : CutJob × ℕ=>pair (mid p.1) (tally p.2))
      (fun p=>R p.1 p.2) := by
    let src := fun p : CutJob × ℕ=>pair (mid p.1) (tally p.2)
    let p := copy src
    have deg := (p.first.second.second.both p.second).computes.then_ (degree_at.reindex
      (fun p : CutJob × ℕ=>(p.1.masks,p.2)))
    have excess := (deg.both p.first.first.computes).then_ (difference
      (fun p : CutJob × ℕ=>tally (degree p.1.masks p.2)) (fun p=>tally p.1.cut)).computes
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty excess (constant src [false]).computes (constant src [true]).computes).congr
    intro p
    by_cases h : p.1.cut < degree p.1.masks p.2
    · simp [R,h,tally,show degree p.1.masks p.2-p.1.cut ≠ 0 by omega]
    · simp [R,h,tally,show degree p.1.masks p.2-p.1.cut = 0 by omega]
  let pre := (actual_cut.both (copy CutJob.src).second.computes).then_
    ((width.both (copy mid)).computes)
  apply (pre.then_ (bounded_column mid (fun a=>a.n) width R unit)).congr
  intro a
  simp [gathered,CutJob.flags,R,List.map_eq_flatMap]

#print axioms bounded_column
#print axioms degree_total
#print axioms actual_cut
#print axioms actual_flags
end SharpETH.HighLaunch
