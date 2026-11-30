import Paper7.NativeValueStages

/-! A public Boolean choice and a fixed list of independent ordinary
postprocessings still use one joint O1 round. This is applied to the
64 actual masks of a mode witness before its final threshold is tested. -/
noncomputable section
namespace Paper7.NativeValueOracle.Stage
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

theorem append {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) {src u v:α→Files.Word}
    (left:Stage O src u) (right:Stage O src v):Stage O src (fun a=>u a++v a):=
  (left.both O std right).after (joined u v).computes

theorem flat {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) (src:α→Files.Word) (n:ℕ)
    (f:α→Fin n→Files.Word) (ops:∀i,Stage O src (fun a=>f a i)):
    Stage O src (fun a=>(List.finRange n).flatMap (f a)):=by
  induction n with
  | zero=>exact Stage.ordinary O std (constant src []).computes
  | succ n ih=>
    apply ((ops 0).append O std (ih (fun a i=>f a i.succ) (fun i=>ops i.succ))).congr
    intro a;rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]

theorem choose {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) {src yes no:α→Files.Word} {b:α→Bool}
    (flag:Prints src (fun a=>[b a])) (left:Stage O src yes) (right:Stage O src no):
    Stage O src (fun a=>if b a then yes a else no a):=by
  have f:=Stage.ordinary O std flag.computes
  let inside:=fun a=>pair [b a] (pair (yes a) (no a))
  have all_:Stage O src inside:=f.both O std (left.both O std right)
  let s:=copy inside
  exact all_.after (NativeDfsLeaf.MaskFile.choose s.first s.second.first s.second.second).computes

end Paper7.NativeValueOracle.Stage
#print axioms Paper7.NativeValueOracle.Stage.flat
