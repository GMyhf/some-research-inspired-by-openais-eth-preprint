import Paper7.GlobalParityConjunctionSchedule

/-! Each merge retains the output of the left file across the entire
right file. Its true predecessor distance is physically obtained by a
measured execution of the complete right-hand gate stream. -/
namespace Paper7.GlobalParityPhysicalJoin
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityGateBlocks GlobalParityMatchingRecords GlobalParityTruthRecords
def merge (p q:Code d):Code d:=.append (.append p q) (.measured (q.emit cost)
  (line (.bin (· && ·) (idx _) (.constant 0))))
theorem length_ (p:Code d) (v:Fin d→ℕ):((p.emit cost).text v).length=(p.denote val_ v).length:=by
  rw [mass val_ cost (fun _=>1) charged];simp [charge]
theorem merged (p q:Code d) (v:Fin d→ℕ):(merge p q).denote val_ v=join (p.denote val_ v) (q.denote val_ v):=by
  change _++[Row.binary (· && ·) ((idx d).eval (extend v ((q.emit cost).text v).length)) 0]=_++[_]
  rw [idx_val,length_];rfl
theorem map_join (name_:I→J) (p q:List (Row I)):(join p q).map (mapped name_)=join (p.map (mapped name_)) (q.map (mapped name_)):=by
  simp [join,mapped]
theorem map_conj (name_:I→J) (ps:List (List (Row I))):
    (conjunction ps).map (mapped name_)=conjunction (ps.map (List.map (mapped name_))):=by
  induction ps with | nil=>rfl | cons p ps ih=>rw [conjunction,map_join,ih];rfl
theorem map_ones (name_:I→J) (xs:List I):(ones xs).map (mapped name_)=ones (xs.map name_):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw [ones,List.map_append,ih,List.map_cons,ones];cases xs <;>rfl
theorem map_comp (f:I→J) (g:J→K) (xs:List (Row I)):
    (xs.map (mapped f)).map (mapped g)=xs.map (mapped (g∘f)):=by
  rw [List.map_map];apply List.map_congr_left;intro a _;cases a <;>rfl
theorem map_root (name_:I→J) (xs:List I):
    (GlobalParityRootRecords.records xs).map (mapped name_)=GlobalParityRootRecords.records (xs.map name_):=by
  induction xs with | nil=>rfl | cons x xs ih=>simp [GlobalParityRootRecords.records,ih,mapped,GlobalParityRootRecords.nand]
#print axioms merged
#print axioms map_ones
end Paper7.GlobalParityPhysicalJoin

