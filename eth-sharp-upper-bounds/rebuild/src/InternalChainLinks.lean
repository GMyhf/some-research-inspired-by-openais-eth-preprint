import ChainStepRecord
import FramedRecordCount
import NativeProducerAssembly

/-! Actual equality-chain initialization from the computed external bank. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files

structure ChainBankData where
  v : Nat
  ext : List Word

def ChainBankData.source (a : ChainBankData) := pair (tally a.v) (serial a.ext)
def ChainBankData.links (a : ChainBankData) := a.ext.length-3

theorem measured_links :
    Computes ChainBankData.source (fun a=>tally a.links) := by
  let src := ChainBankData.source
  let p := copy src
  let edges := p.second.computes.then_ (count_framed_records.reindex ChainBankData.ext)
  let three := constant src (tally 3)
  have diff := (difference (fun a : ChainBankData=>tally a.ext.length) (fun _=>tally 3)).computes
  exact ((edges.both three.computes).then_ diff).congr (fun a=>by simp [ChainBankData.links,tally])

def ChainBankData.linkBank (a : ChainBankData) := (List.range a.links).map (internalWireKey a.v)

private theorem branch_zero {I : Type} {s a y z : I → Word}
    (test : Computes s a) (yes : Computes s y) (no : Computes s z) :
    Computes s (fun i=>if (a i).length=0 then y i else z i) := by
  let p := copy (fun i=>pair (a i) (pair (y i) (z i)))
  exact (test.both (yes.both no)).then_ (p.first.ifEmpty p.second.first p.second.second).computes

theorem prepared_internal_links :
    Computes ChainBankData.source (fun a=>serial a.linkBank) := by
  let src := ChainBankData.source
  let n : ChainBankData → Nat := fun a=>a.links+1
  let p := copy src
  let I := Σ a : ChainBankData, Fin (n a)
  let c : I → Word := fun z=>pair (src z.1) (tally z.2.val)
  let q := copy c
  have links := q.first.computes.then_ (measured_links.reindex (fun z : I=>z.1))
  let smaller := (links.both q.second.computes).then_
    (difference (fun z : I=>tally z.1.links) (fun z=>tally z.2.val)).computes
  let actual := (((constant c [true]).append (q.first.first.both q.second)).both (constant c [])).computes
  let row : ChainBankData → Nat → Word := fun a j=>
    if j<a.links then pair (internalWireKey a.v j) [] else []
  have cb : Computes c (fun z=>row z.1 z.2.val) := by
    apply (branch_zero smaller (constant c []).computes actual).congr
    intro z
    have h : z.1.links-z.2.val=0 ↔ ¬z.2.val<z.1.links := by omega
    change (if (tally ((tally z.1.links).length-(tally z.2.val).length)).length=0 then []
      else pair (internalWireKey z.1.v z.2.val) []) = if z.2.val<z.1.links then _ else _
    simp only [tally,List.length_replicate,h,ite_not]
  let loop := collect_rows src n row (fun _=>Nat.zero_lt_succ _) cb
  have size : Computes src (fun a=>tally (n a)) :=
    (measured_links.append (constant src [true]).computes).congr (fun a=>by
      simp [n,tally,List.replicate_add])
  apply (p.computes.both size).then_ loop |>.congr
  intro a
  unfold NativeDfsBatch.collected serial SharpUpper.Canonical.serial ChainBankData.linkBank
  rw [show n a = a.links+1 from rfl,List.range_succ,List.flatMap_append,
    List.flatMap_singleton,List.flatMap_map]
  have zero : row a a.links=[] := by simp [row]
  rw [zero,List.append_nil]
  apply List.flatMap_congr
  intro j h
  simp [row,List.mem_range.mp h,pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,
    SharpUpper.Canonical.pair,SharpUpper.Canonical.unary,SharpUpper.Canonical.tally,
    CircuitLanguages.Fields.unary]

#print axioms measured_links
#print axioms prepared_internal_links
end
end SharpETH.Fixed.Producer
