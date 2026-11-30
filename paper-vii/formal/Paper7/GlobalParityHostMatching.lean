import Paper7.GlobalParityHostIncidence
import Paper7.GlobalParityPhysicalJoin

/-! The matching component is emitted on all actual host vertices.
Within a vertex it consumes exactly the source's two incidence lists.
It appends the original two-sided check and the original conjunction. -/
namespace Paper7.GlobalParityHostMatching
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityGateBlocks GlobalParityHostIncidence GlobalParityMatchingRecords GlobalParityTruthRecords
open GlobalParityPhysicalJoin GlobalParityMatchingSchedule GlobalParityPublicArcNames PermanentEncoding HCSwitch
abbrev Group (k:ℕ):=Term k×Term k
def group_ {k:ℕ} (z:Group k) (v:Fin k→ℕ):=(z.1.eval v,z.2.eval v)
def move {k m:ℕ} (f:Fin k→Fin m) (z:Group k):Group m:=(z.1.rename f,z.2.rename f)
theorem moved (f:Fin k→Fin m) (z:Group k) (v:Fin m→ℕ):group_ (move f z) v=group_ z (v∘f):=by simp [group_,move,Term.renamed]
def check_ {k:ℕ} (z:Group k):Code k:=merge (check (outgoing z.1 z.2)) (check (incoming z.1 z.2))
def local_ (z:ℕ×ℕ):List (Row ℕ):=join (ones (visit z.1 z.2 (numeric z.1 z.2))) (ones (visit z.1 z.2 (fun j=>numeric z.1 j z.2)))
theorem same (z:Group k) (v:Fin k→ℕ):(check_ z).denote val_ v=local_ (group_ z v):=by
  rw [check_,merged,original,original,(actual z.1 z.2 v).1,(actual z.1 z.2 v).2];rfl
def vertices (D:Term k):Blocks Group k:=.each D (.one (D.up,idx _))
theorem visited (D:Term k) (v:Fin k→ℕ):
    (vertices D).denote group_ v=(List.range (D.eval v)).map (D.eval v,·):=by
  rw [vertices,Blocks.denote,List.map_eq_flatMap];apply List.flatMap_congr;intro j _
  change [(D.up.eval (extend v j),(idx k).eval (extend v j))]=_;rw [Term.lifted,idx_val]
def program (D:Term k):Code k:=GlobalParityConjunctionSchedule.build move check_ (vertices D)
theorem numeric_ (D:Term k) (v:Fin k→ℕ):(program D).denote val_ v=
    conjunction ((List.range (D.eval v)).map (fun j=>local_ (D.eval v,j))):=by
  rw [program,GlobalParityConjunctionSchedule.correct group_ move check_ local_ moved same,visited,List.map_map];rfl
theorem local_source (i:Fin (d+1)):
    (single (GraphEdgeLists.out (loopless _)) (GraphEdgeLists.incoming (loopless _)) i).map (mapped (fun e=>(number d e).val))=
      local_ (d+1,i.val):=by
  rw [single,List.dedup_eq_self.mpr (nodup i).1,List.dedup_eq_self.mpr (nodup i).2,map_join,map_ones,map_ones,(GlobalParityHostIncidence.source i).1,(GlobalParityHostIncidence.source i).2];rfl
theorem source_ (D:Term k) (v:Fin k→ℕ) (dimension:D.eval v=d+1):
    (program D).denote val_ v=(conjunction (List.ofFn (single (GraphEdgeLists.out (loopless (d+1))) (GraphEdgeLists.incoming (loopless _))))).map
      (mapped (fun e=>(number d e).val)):=by
  rw [numeric_,dimension,map_conj,List.map_ofFn,List.ofFn_eq_map,←List.map_coe_finRange,List.map_map]
  apply congrArg conjunction;apply List.map_congr_left;intro j _;exact (local_source j).symm
#print axioms source_
end Paper7.GlobalParityHostMatching

