import Paper7.NormalBarrierSparseLearnErase
import Paper7.NormalBarrierSparseLearnPath

namespace Paper7.NormalBarrier.SparseLearner
open LowWeight
open SparseRecognition (Support F)
abbrev tailIds (w p:ℕ):=(List.finRange w).drop p

structure Chart (t:ℕ) (f:Support w→F) (s:Cursor w):Prop where
  named:∀i:Fin w,i∈s.Z∨i∈s.O ↔ i.val<s.pos
  dis:Disjoint s.Z s.O
  end_:s.phase=.confirm → s.pos=w
  win:s.phase≠.probe → Winner f ∅ ∅ (NormalBarrier.greedy t f (tailIds w s.pos) s.Z s.O)

theorem initial_chart (w t:ℕ) (f:Support w→F) (fuel:ℕ) (ts:List (Support w)):Chart t f (fresh w fuel ts):=by
  refine ⟨?_,by simp [fresh],by intro h;contradiction,fun h=>(h rfl).elim⟩;intro i;simp [fresh]

theorem clear (s:Cursor w) (h:Chart t f s) (zero:s.pos=0):s.Z=∅ ∧ s.O=∅:=by
  have empty (i:Fin w):i∉s.Z ∧ i∉s.O:=by
    have d:=h.named i;rw [zero] at d;simpa using d.not.mpr (Nat.not_lt_zero _)
  exact ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun i=>(empty i).1),
    Finset.eq_empty_iff_forall_notMem.mpr (fun i=>(empty i).2)⟩

theorem full (s:Cursor w) (h:Chart t f s) (end_:s.pos=w):s.O=s.Zᶜ:=by
  ext i
  have either: i∈s.Z∨i∈s.O:=(h.named i).mpr (by rw [end_];exact i.isLt)
  have no:¬(i∈s.Z ∧ i∈s.O):=fun q=>Finset.disjoint_left.mp h.dis q.1 q.2
  simp only [Finset.mem_compl];tauto

theorem probe_chart (s:Cursor w) (h:Chart t f s) (zero:s.pos=0)
    (win:Winner f ∅ ∅ (NormalBarrier.greedy t f (List.finRange w) ∅ ∅)):Chart t f (probeStep s):=by
  obtain ⟨zs,os⟩:=clear s h zero
  refine ⟨h.named,h.dis,?_,?_⟩
  · intro last_;by_cases none:w=0
    · exact zero.trans none.symm
    · simp [probeStep,none] at last_
  · intro _;change Winner f ∅ ∅ (NormalBarrier.greedy t f (tailIds w s.pos) s.Z s.O)
    simpa only [zero,zs,os,tailIds,List.drop_zero] using win

theorem old_tail (s:Cursor w) (i:Fin w) (eq:s.pos=i.val):tailIds w s.pos=i::tailIds w (s.pos+1):=by
  have bound:s.pos<(List.finRange w).length:=by rw [List.length_finRange,eq];exact i.isLt
  rw [tailIds,List.drop_eq_getElem_cons bound]
  congr 1;apply Fin.ext;simpa only [List.getElem_finRange] using eq

theorem pin_chart (s:Cursor w) (h:Chart t f s) (ph:s.phase=.pin) (j:Fin w) (idx:s.pos=j.val) (b:Bool)
    (actual:b=NormalBarrier.test t f (insert j s.Z) s.O):Chart t f (pinStep s b):=by
  let s':=pinStep s b
  have zd:s'.Z=(if b then insert j s.Z else s.Z):=by change (if b then changeSet s.Z s.pos true else s.Z)=_;rw [idx,sets_true]
  have od:s'.O=(if b then s.O else insert j s.O):=by change (if b then s.O else changeSet s.O s.pos true)=_;rw [idx,sets_true]
  have fresh:j∉s.Z ∧ j∉s.O:=by have hv:=h.named j;rw [idx] at hv;simpa using hv.not.mpr (Nat.lt_irrefl _)
  have yes:=h.win (by rw [ph];decide)
  have eq:NormalBarrier.greedy t f (tailIds w s.pos) s.Z s.O=NormalBarrier.greedy t f (tailIds w (s.pos+1)) s'.Z s'.O:=by
    rw [old_tail s j idx,NormalBarrier.greedy,←actual,zd,od];cases b <;>rfl
  change Chart t f s'
  refine ⟨?_,?_,?_,fun _=>eq ▸ yes⟩
  · intro i;change (i∈s'.Z∨i∈s'.O)↔i.val<s.pos+1
    rw [zd,od];have prev:=h.named i
    by_cases same:i=j
    · subst i;cases b <;>simp [idx]
    · have ne:i.val≠s.pos:=by rw [idx];exact Fin.val_ne_of_ne same
      cases b <;>simp only [Bool.false_eq_true,if_false,if_true,Finset.mem_insert,same,false_or,prev] <;>omega
  · rw [zd,od];cases b
    · exact Finset.disjoint_insert_right.mpr ⟨fresh.1,h.dis⟩
    · exact Finset.disjoint_insert_left.mpr ⟨fresh.2,h.dis⟩
  · intro end_
    have bound:s.pos<w:=by rw [idx];exact j.isLt
    by_cases room:s.pos+1<w
    · simp [s',pinStep,room] at end_
    · change s.pos+1=w;omega

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.pin_chart

