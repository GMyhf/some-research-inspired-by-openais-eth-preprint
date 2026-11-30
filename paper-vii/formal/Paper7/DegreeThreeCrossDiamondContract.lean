import Paper7.DegreeThreeCrossDiamond

/-! Any spanning directed tour of the doubled crossbar has the unique
outside entry and exit, and uses exactly one of the two parallel arcs.
Contracting these two new vertices recovers an actual spanning tour. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Diamond
open Equiv Equiv.Perm
open scoped Classical
variable {V E:Type} (G:Graph V E) (a:E)

theorem from_old (e:Edges a) (x:V) (s:(graph G a).src e=.inl x):
    (∃r:Kept a,e=.inl r ∧ G.src r.val=x) ∨ (e=.inr 0 ∧ G.src a=x):=by
  rcases e with r|j
  · exact .inl ⟨r,rfl,Sum.inl.inj s⟩
  · fin_cases j <;>simp [graph,src] at s ⊢;assumption
theorem to_zero (e:Edges a) (s:(graph G a).dst e=.inr 0):e=.inr 0:=by
  rcases e with r|j
  · cases s
  · fin_cases j <;>simp [graph,dst] at s ⊢
theorem from_zero (e:Edges a) (s:(graph G a).src e=.inr 0):e=.inr 1 ∨ e=.inr 2:=by
  rcases e with r|j
  · cases s
  · fin_cases j <;>simp [graph,src] at s ⊢
theorem from_one (e:Edges a) (s:(graph G a).src e=.inr 1):e=.inr 3:=by
  rcases e with r|j
  · cases s
  · fin_cases j <;>simp [graph,src] at s ⊢

variable (t:(graph G a).Tour)
theorem entry_edge:t.edge (.inl (G.src a))=.inr 0:=by
  let x:=t.next.symm (.inr 0)
  have ends:(graph G a).dst (t.edge x)=.inr 0:=(t.target x).trans (apply_symm_apply ..)
  have named:=to_zero G a _ ends
  have origin:=t.source x
  rw [named] at origin
  change Sum.inl (G.src a)=x at origin
  rw [origin];exact named

def selected:Bool:=decide (t.edge (.inr 0)=.inr 1)
theorem middle_edge:t.edge (.inr 0)=.inr (arc (selected G a t)):=by
  rcases from_zero G a _ (t.source (.inr 0)) with h|h
  · simp only [selected,h,decide_true,arc,if_true]
  · simp [selected,h,arc]
theorem exit_edge:t.edge (.inr 1)=.inr 3:=from_one G a _ (t.source (.inr 1))

variable [Fintype V] [DecidableEq V]
theorem path:∃p:Perm V,p.IsCycleOn Set.univ ∧ p (G.src a)=G.dst a ∧ CycleSplice.added (k:=1) p (G.src a)=t.next:=by
  apply CycleSplice.contract_spanning t.next t.spanning
  · rw [←t.target,entry_edge];rfl
  · intro j;fin_cases j
    change t.next (Sum.inr 0)=Sum.inr 1
    rw [←t.target,middle_edge G a t]
    cases selected G a t <;>rfl
  · rw [←t.target,show (Fin.last 1)=(1:Fin 2) from rfl,exit_edge];rfl

def recover (p:Perm V) (live:p.IsCycleOn Set.univ) (cuts:p (G.src a)=G.dst a)
    (same:CycleSplice.added (k:=1) p (G.src a)=t.next):G.Tour where
  next:=p
  edge:=fun x=>decode a (t.edge (.inl x))
  source x:=by
    rcases from_old G a _ x (t.source (.inl x)) with ⟨r,eq,here⟩|⟨eq,here⟩
    all_goals rw [eq];exact here
  target x:=by
    by_cases eq:x=G.src a
    · subst x;rw [entry_edge G a t];exact cuts.symm
    · rcases from_old G a _ x (t.source (.inl x)) with ⟨r,named,_⟩|⟨_,here⟩
      · have dest:=t.target (.inl x)
        rw [named,←same,CycleSplice.old,if_neg eq] at dest
        rw [named];exact Sum.inl.inj dest
      · exact (eq here.symm).elim
  spanning:=live

omit [Fintype V] in
theorem kept_in (p:Perm V) (live:p.IsCycleOn Set.univ) (cuts:p (G.src a)=G.dst a)
    (same:CycleSplice.added (k:=1) p (G.src a)=t.next):(recover G a t p live cuts same).Uses a:=by
  change decode a (t.edge (.inl (G.src a)))=a
  rw [entry_edge G a t];rfl

theorem recovered (p:Perm V) (live:p.IsCycleOn Set.univ) (cuts:p (G.src a)=G.dst a)
    (same:CycleSplice.added (k:=1) p (G.src a)=t.next):
    extend G a (recover G a t p live cuts same) (kept_in G a t p live cuts same) (selected G a t)=t:=by
  apply Graph.Tour.ext;funext x
  rcases x with x|i
  · change encode a (decode a (t.edge (.inl x)))=t.edge (.inl x)
    rcases from_old G a _ x (t.source (.inl x)) with ⟨r,eq,_⟩|⟨eq,_⟩
    · rw [eq];simp [decode,encode,r.property]
    · rw [eq];simp [decode,encode]
  · fin_cases i
    · exact (middle_edge G a t).symm
    · exact (exit_edge G a t).symm
end Paper7.DegreeThreeHamiltonian.PlaneCross.Diamond
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Diamond.recovered
