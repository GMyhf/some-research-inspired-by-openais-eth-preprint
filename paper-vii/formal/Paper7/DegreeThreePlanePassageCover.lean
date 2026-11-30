import Paper7.DegreeThreePlaneDeckCover
import Paper7.DegreeThreePlaneFrontier

/-! Every new duplicated upper/lower choice is touched by the actual
next chain of ladders. Therefore remaining parallel-edge witnesses
descend only from unresolved original ports, on their actual carried
edge addresses. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover
open Series
open Passage
open scoped Classical
variable {L:Type}
theorem classify (a b:L):(k:ℕ)→∀l:Labels L k,colored (fun v=>v=a ∨ v=b) k l→
    l=keep k a ∨ l=keep k b ∨ ∃j bit,l=shade k j bit
  | 0,l,h=>h.elim (fun eq=>.inl eq) (fun eq=>.inr (.inl eq))
  | k+1,.inl l,h=>by
    rcases classify a b k l h with eq|eq|⟨j,bit,eq⟩
    · exact .inl (congrArg Sum.inl eq)
    · exact .inr (.inl (congrArg Sum.inl eq))
    · right;right;refine ⟨j.castSucc,bit,?_⟩
      unfold shade;rw [Fin.lastCases_castSucc];exact congrArg Sum.inl eq
  | k+1,.inr bit,_=>by
    right;right;refine ⟨Fin.last k,bit,?_⟩
    unfold shade;rw [Fin.lastCases_last]

theorem touched (U:Wired L) (track:ℕ→L) (k:ℕ) (a b:L) (ne:a≠b) (l:Labels L k)
    (yes:colored (fun v=>v=a ∨ v=b) k l):(Series.deck U track k).Touches (Passage.line k a b ne) ((Series.deck U track k).signal l):=by
  let Q:=fun j:Fin (k+1)=>(⟨(from_ a j,to_ b j),Passage.separate a b ne j⟩:Wired.Pair (Labels L k))
  have mem (j:Fin (k+1)):Q j∈Passage.line k a b ne:=List.mem_ofFn.mpr ⟨j,rfl⟩
  rcases classify a b k l yes with rfl|rfl|⟨j,bit,rfl⟩
  · exact ⟨Q 0,mem 0,.inl rfl⟩
  · refine ⟨Q (Fin.last k),mem _,.inr ?_⟩
    change _=(Series.deck U track k).signal (to_ b (Fin.last k))
    unfold to_;rw [Fin.lastCases_last]
  · cases bit
    · refine ⟨Q j.succ,mem _,.inl ?_⟩
      change _=(Series.deck U track k).signal (from_ a j.succ)
      unfold from_;rw [Fin.cases_succ]
    · refine ⟨Q j.castSucc,mem _,.inr ?_⟩
      change _=(Series.deck U track k).signal (to_ b j.castSucc)
      unfold to_;rw [Fin.lastCases_castSucc]

theorem passage (W:Wired L) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)) (front back:Bool)
    (hard:∀v∈es,∀z:W.G.Tour,z.Uses v.1) (future:W.E→Prop)
    (old:Covers W.G (fun e=>e=a ∨ e=b ∨ future e)):
    Covers (Frontier.path W a b ne es).G (image (Frontier.original W a b ne es front back hard).extent future):=by
  let U:=Frontier.all W
  let tr:=fun j=>(Frontier.data es a j).1
  let side:=fun j=>(Frontier.data es a j).2
  have use_:∀i<es.length,∀t:U.G.Tour,t.Uses (U.signal (tr i)):=by
    intro i hi t;change t.Uses ((Frontier.data es a i).1);rw [Frontier.data_at es a i hi]
    exact hard _ (List.getElem_mem hi) t
  let R:=DeckTails.build U tr side es.length use_
  let d:=Series.deck U tr es.length
  let ps:=Passage.line es.length a b ne
  have nonempty:ps≠[]:=by
    intro eq;have h:=congrArg List.length eq;change (List.ofFn _).length=0 at h;rw [List.length_ofFn] at h;omega
  have start:Covers U.G (visible U (fun v=>v=a ∨ v=b) future):=by
    apply mono old;intro e h
    rcases h with eq|eq|p
    · exact .inl ⟨e,.inl eq,rfl⟩
    · exact .inl ⟨e,.inr eq,rfl⟩
    · exact .inr p
  have middle:Covers d.G (marks d ps (image R.extent future)):=by
    apply mono (PlaneCover.deck U tr side _ _ start es.length use_);intro e h
    rcases h with ⟨l,hl,rfl⟩|q
    · exact .inl (touched U tr es.length a b ne l hl)
    · exact .inr q
  apply mono (PlaneCover.line d front back ps nonempty (image R.extent future) middle)
  rintro e ⟨_,⟨x,h,rfl⟩,eq⟩
  exact ⟨x,h,eq⟩
end Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover.passage
