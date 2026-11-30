import Paper7.NormalBarrierPrimeFile
import Paper7.WordClassPhysicalLists

/-! The public first pass enumerates every prime through the original
quadratic cap. All trials and every byte of its retained list are paid. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.PrimeFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def below (B : ℕ) : List ℕ := (List.range (B+1)).filter (fun p=>decide p.Prime)

theorem frame_pair (a b : Word) : Files.pair a b=Files.pair a []++b := by
  simp [Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem filtered_frames (xs : List ℕ) : names (xs.filter (fun p=>decide p.Prime))=
    xs.flatMap (fun p=>if p.Prime then Files.pair (tally p) [] else []) := by
  induction xs with
  | nil=>rfl
  | cons p xs ih=>
      by_cases yes:p.Prime
      · simp only [List.filter_cons,decide_eq_true yes,if_true,List.flatMap_cons,if_pos yes]
        change Files.pair (tally p) (names (xs.filter (fun p=>decide p.Prime)))=_
        rw [frame_pair,ih]
      · simp only [List.filter_cons,decide_eq_false yes,Bool.false_eq_true,if_false,List.flatMap_cons,
          if_neg yes,List.nil_append]
        exact ih

theorem enumerated : Prints tally (fun B=>names (below B)) := by
  let src:=fun B:ℕ=>tally B
  let s:=fun z:ΣB:ℕ,Fin (B+1)=>pair (src z.1) (tally z.2.val)
  have number:Prints s (fun z=>tally z.2.val):=(copy s).second
  have flag:=primality number
  have record:Prints s (fun z=>if z.2.val.Prime then pair (tally z.2.val) [] else []):=by
    apply (NativeDfsLeaf.MaskFile.choose flag (number.both (constant s [])) (constant s [])).congr
    intro z;simp
  apply (ChoiceGrid.collect src (fun B=>B+1)
    (fun _ j=>if j.val.Prime then pair (tally j.val) [] else []) (copy src).successor record).congr
  intro B
  rw [below,filtered_frames,←List.map_coe_finRange,List.flatMap_map]

theorem originals (w t : ℕ) : below (cap (w*t.choose 2+1))=candidates w t := rfl

end Paper7.NormalBarrier.Isolation.PrimeFile
#print axioms Paper7.NormalBarrier.Isolation.PrimeFile.enumerated
