import Paper7.GlobalParityMatchingSchedule
import Paper7.GlobalParityPublicArcNames

/-! The complete host enumerates outgoing and incoming arcs in the
original order. The diagonal is skipped; the compact edge ordinal
consumes exactly d-1 columns for each row. -/
namespace Paper7.GlobalParityHostIncidence
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open PermanentEncoding HCSwitch GlobalParityPublicArcNames
open GlobalParityMatchingSchedule
def compact (D i j:Term k):Term k:=(i.times (D.minus (.constant 1))).plus
  (j.minus ((Term.constant 1).minus ((Term.constant 1).minus ((j.plus (.constant 1)).minus i))))
theorem compact_ (D i j:Term k) (v:Fin k→ℕ):(compact D i j).eval v=i.eval v*(D.eval v-1)+slot (i.eval v) (j.eval v):=by
  change (i.times (D.minus (.constant 1))).eval v+(j.eval v-(1-(1-(j.eval v+1-i.eval v))))=_
  rw [Term.times_value];change i.eval v*(D.eval v-1)+(j.eval v-(1-(1-(j.eval v+1-i.eval v))))=_
  unfold slot;split <;>omega
def diff (i j:Term k) (p:Blocks A k):Blocks A k:=.test i j (.test j i .empty p) p
theorem diff_ (a:∀{k},A k→(Fin k→ℕ)→X) (i j:Term k) (p:Blocks A k) (v:Fin k→ℕ):
    (diff i j p).denote a v=if i.eval v=j.eval v then [] else p.denote a v:=by
  unfold diff;simp only [Blocks.denote];split_ifs <;>first | rfl | omega
def outgoing (D i:Term k):Blocks Term k:=.each D (diff i.up (idx _) (.one (compact D.up i.up (idx _))))
def incoming (D i:Term k):Blocks Term k:=.each D (diff i.up (idx _) (.one (compact D.up (idx _) i.up)))
def numeric (n i j:ℕ):=i*(n-1)+slot i j
def visit (D i:ℕ) (f:ℕ→ℕ):=(List.range D).flatMap fun j=>if i=j then [] else [f j]
theorem actual (D i:Term k) (v:Fin k→ℕ):
    (outgoing D i).denote termVal v=visit (D.eval v) (i.eval v) (numeric (D.eval v) (i.eval v)) ∧
    (incoming D i).denote termVal v=visit (D.eval v) (i.eval v) (fun j=>numeric (D.eval v) j (i.eval v)):=by
  constructor
  all_goals
    simp only [outgoing,incoming,visit];rw [Blocks.denote];apply List.flatMap_congr;intro j _
    rw [diff_,Term.lifted,idx_val];split
    · rfl
    · change [(compact _ _ _).eval _]=_;rw [compact_];simp only [Term.lifted,idx_val];rfl
def outRow (i:Fin (d+1)) (j:Fin (d+1)):Option (Edge (loopless (d+1))):=if h:loopless _ i j=true then some ⟨(i,j),h⟩ else none
def inRow (i:Fin (d+1)) (j:Fin (d+1)):Option (Edge (loopless (d+1))):=if h:loopless _ j i=true then some ⟨(j,i),h⟩ else none
theorem nodup (i:Fin (d+1)):(GraphEdgeLists.out (loopless _) i).Nodup ∧ (GraphEdgeLists.incoming (loopless _) i).Nodup:=by
  constructor
  · change ((List.finRange _).filterMap (outRow i)).Nodup
    apply List.Nodup.filterMap _ (List.nodup_finRange _);intro a b c ha hb
    have key (j:Fin (d+1)) (h:c∈outRow i j):c.val.2=j:=by
      unfold outRow at h;split at h <;>simp_all
      subst c;rfl
    exact (key a ha).symm.trans (key b hb)
  · change ((List.finRange _).filterMap (inRow i)).Nodup
    apply List.Nodup.filterMap _ (List.nodup_finRange _);intro a b c ha hb
    have key (j:Fin (d+1)) (h:c∈inRow i j):c.val.1=j:=by
      unfold inRow at h;split at h <;>simp_all
      subst c;rfl
    exact (key a ha).symm.trans (key b hb)
theorem source (i:Fin (d+1)):
    (GraphEdgeLists.out (loopless _) i).map (fun e=>(number d e).val)=visit (d+1) i.val (numeric (d+1) i.val) ∧
    (GraphEdgeLists.incoming (loopless _) i).map (fun e=>(number d e).val)=visit (d+1) i.val (fun j=>numeric (d+1) j i.val):=by
  constructor
  · rw [GraphEdgeLists.out,List.filterMap_eq_flatMap_toList,List.map_flatMap,visit,←List.map_coe_finRange,List.flatMap_map]
    apply List.flatMap_congr;intro j _
    by_cases same:i=j
    · subst j;simp [loopless]
    · have h:loopless _ i j=true:=decide_eq_true same
      rw [dif_pos h,if_neg (fun eq=>same (Fin.ext eq))]
      change [(number d ⟨(i,j),h⟩).val]=_;rw [index_];rfl
  · rw [GraphEdgeLists.incoming,List.filterMap_eq_flatMap_toList,List.map_flatMap,visit,←List.map_coe_finRange,List.flatMap_map]
    apply List.flatMap_congr;intro j _
    by_cases same:i=j
    · subst j;simp [loopless]
    · have h:loopless _ j i=true:=decide_eq_true (Ne.symm same)
      rw [dif_pos h,if_neg (fun eq=>same (Fin.ext eq))]
      change [(number d ⟨(j,i),h⟩).val]=_;rw [index_];rfl
#print axioms actual
#print axioms source
end Paper7.GlobalParityHostIncidence

