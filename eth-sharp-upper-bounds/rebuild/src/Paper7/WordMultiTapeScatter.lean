import Paper7.WordMultiTapeFlatBlock

/-! A list of one-bit copies fills a fresh region of Boolean memory.
Reads may be repeated. Destinations may also repeat when they designate
the same source, so no injectivity of the entire input layout is needed. -/
namespace Paper7.WordSimulation.MultiTape.Flat.Scatter
open Interpreter

abbrev Move:=ℕ×ℕ
def line (p : Move) : Row:=binaryRow p.2 (fun a _=>a) ⟨p.1,false⟩ ⟨p.1,false⟩
def program (ps : List Move):=ps.map line

theorem scopes (ps : List Move) (b : ℕ) (hi : ∀p∈ps,b≤p.2) : Above b (program ps) := by
  intro r hr
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
  exact hi p hp

theorem written (m : ℤ→Bool) (p : Move) : writeRow 0 m (line p) p.2=m p.1:=by
  simpa [line,read_binary,sample] using last_write m (line p)

theorem outside (m : ℤ→Bool) (ps : List Move) (i : ℕ) (miss : ∀p∈ps,i≠p.2) : rows 0 m (program ps) i=m i := by
  induction ps generalizing m with
  | nil=>rfl
  | cons p ps ih=>
    exact (ih _ (fun q h=>miss q (List.mem_cons_of_mem _ h))).trans (other_write m (line p) i (miss p List.mem_cons_self))

theorem recovered (m : ℤ→Bool) (ps : List Move) (b : ℕ) (lo : ∀p∈ps,p.1<b) (hi : ∀p∈ps,b≤p.2)
    (consistent : ∀p∈ps,∀q∈ps,p.2=q.2→p.1=q.1) : ∀r∈ps,rows 0 m (program ps) r.2=m r.1 := by
  induction ps generalizing m with
  | nil=>simp
  | cons p ps ih=>
    let M:=writeRow 0 m (line p)
    have earlier (q : Move) (hq : q∈ps) : M q.1=m q.1:=by
      have read_:=lo q (List.mem_cons_of_mem _ hq)
      have write_:=hi p List.mem_cons_self
      exact other_write _ (line p) _ (by change q.1≠p.2;omega)
    have tail:=ih M (fun q h=>lo q (List.mem_cons_of_mem _ h)) (fun q h=>hi q (List.mem_cons_of_mem _ h))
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
#print axioms Paper7.WordSimulation.MultiTape.Flat.Scatter.recovered
