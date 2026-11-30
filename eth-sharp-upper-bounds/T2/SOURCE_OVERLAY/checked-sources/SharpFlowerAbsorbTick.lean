import SharpFlowerAbsorb

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (choose)

structure AbsorbTick where
  a : Absorption
  rest : List (Finset (Fin a.row.n))
  old : Bool

def blockState {n : ℕ} (C : Finset (Fin n)) (i j : ℕ) (rows : List (Finset (Fin n))) (old : Bool) : Word :=
  pair (bits C) (pair (tally i) (pair (tally j) (pair (records rows) [old])))
def AbsorbTick.input (a : AbsorbTick) : Word :=
  false::blockState a.a.row.C a.a.earlierRank a.a.testedRank (a.a.row.H::a.rest) a.old
def AbsorbTick.out (a : AbsorbTick) : Word :=
  a.rest.isEmpty::blockState a.a.row.C (a.a.earlierRank+1) a.a.testedRank a.rest
    (a.old || decide a.a.blocked)

theorem actual_absorb_tick : Prints AbsorbTick.input AbsorbTick.out := by
  let s := AbsorbTick.input
  have f : Prints s (fun a=>pair (bits a.a.row.C) (pair (tally a.a.earlierRank) (pair (tally a.a.testedRank)
    (pair (pair (bits a.a.row.H) (records a.rest)) [a.old])))) := dropOne _ _
  have C := f.first
  have i := f.second.first
  have j := f.second.second.first
  have H := f.second.second.second.first.first
  have todo := f.second.second.second.first.second
  have old := f.second.second.second.second
  have ask : Prints s (fun a=>a.a.input) := (H.both C).both (i.both j)
  have tested := ask.then_ (actual_absorption.reindex AbsorbTick.a)
  have b := choose old (constant s [true]) tested
  have flag : Prints s (fun a=>[a.rest.isEmpty]) := by
    apply (todo.ifEmpty (constant s [true]) (constant s [false])).congr
    intro a
    cases a.rest with
    | nil=>rfl
    | cons C q=>
      change (if (Fields.unary (bits C).length ++ (bits C ++ records q)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  apply (flag.append (C.both (i.successor.both (j.both (todo.both b))))).congr
  intro a
  cases h:a.old <;> simp [AbsorbTick.out,blockState,h]

#print axioms actual_absorb_tick
end ETHSharpOuter.SparseDfs.Flower
