import Paper7.WordMultiTapeScatter

/-! A scatter may also copy downwards into an earlier bank. Disjointness
of the actual source and destination cells is enough for such a pass. -/
namespace Paper7.WordSimulation.MultiTape.Flat.Scatter
open Interpreter

theorem separated (m : ℤ→Bool) (ps : List Move)
    (safe : ∀p∈ps,∀q∈ps,p.1≠q.2) (consistent : ∀p∈ps,∀q∈ps,p.2=q.2→p.1=q.1) :
    ∀r∈ps,rows 0 m (program ps) r.2=m r.1 := by
  induction ps generalizing m with
  | nil=>simp
  | cons p ps ih=>
    let M:=writeRow 0 m (line p)
    have earlier (q : Move) (hq : q∈ps) : M q.1=m q.1:=other_write m (line p) q.1 (safe q (List.mem_cons_of_mem _ hq) p List.mem_cons_self)
    have tail:=ih M (fun x hx y hy=>safe x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      (fun r hr q hq=>consistent r (List.mem_cons_of_mem _ hr) q (List.mem_cons_of_mem _ hq))
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hit
    · by_cases again : ∃q∈ps,q.2=r.2
      · obtain ⟨q,hq,same⟩:=again
        have also:=consistent q (List.mem_cons_of_mem _ hq) r List.mem_cons_self same
        change rows 0 M (program ps) r.2=_
        rw [←same,tail q hq,earlier q hq,also]
      · have none (q : Move) (hq : q∈ps) : r.2≠q.2:=fun e=>again ⟨q,hq,e.symm⟩
        exact (outside M ps r.2 none).trans (written m r)
    · exact (tail r hit).trans (earlier r hit)

end Paper7.WordSimulation.MultiTape.Flat.Scatter
#print axioms Paper7.WordSimulation.MultiTape.Flat.Scatter.separated
