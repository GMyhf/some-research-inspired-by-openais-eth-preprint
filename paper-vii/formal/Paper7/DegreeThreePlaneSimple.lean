import Paper7.DegreeThreePlanePassageCover
import Paper7.DegreeThreePlaneOccurrence

/-! After all source occurrences have been processed, any hypothetical
parallel-edge pair would require an unprocessed source port. All
variable and clause ports of a live exact-one table have appeared. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.PlaneCover
open scoped Classical
variable {L:Type} {W:Wired L}
def awaiting {ps:List (Wired.Pair L)} (S:Growing.State W ps) (rest:List (Wired.Pair L)) (e:S.net.E):Prop:=
  ∃p∈rest,e=S.ports (W.signal p.val.1) ∨ e=S.ports (W.signal p.val.2)

theorem added {ps:List (Wired.Pair L)} (S:Growing.State W ps) (p:Wired.Pair L)
    (cross:List (Fin ps.length)) (rest:List (Wired.Pair L)) (old:Covers S.net.G (awaiting S (p::rest))):
    Covers (Growing.add S p cross).net.G (awaiting (Growing.add S p cross) rest):=by
  let a:=S.ports (W.signal p.val.1);let b:=S.ports (W.signal p.val.2)
  have begin_:Covers S.net.G (fun e=>e=a ∨ e=b ∨ awaiting S rest e):=by
    apply mono old;rintro e ⟨q,h,side⟩
    rcases List.mem_cons.mp h with same|tail
    · subst q;exact side.imp_right Or.inl
    · exact .inr (.inr ⟨q,tail,side⟩)
  let es:=Growing.across S cross
  let ne: a≠b:=(Growing.signals S p).property
  let hard:=Growing.across_forced S cross
  let R:=Frontier.original S.net a b ne es true true hard
  apply mono (passage S.net a b ne es true true hard (awaiting S rest) begin_)
  rintro e ⟨v,⟨q,hq,oldside⟩,eq⟩
  refine ⟨q,hq,?_⟩
  rcases oldside with rfl|rfl
  · exact .inl eq
  · exact .inr eq

theorem scheduled (W:Wired L) (rank:Wired.Pair L→ℕ) (ps rest:List (Wired.Pair L))
    (start:W.PendingSimple (ps++rest)):
    Covers (Schedule.build W rank ps).net.G (awaiting (Schedule.build W rank ps) rest):=by
  induction ps generalizing rest with
  | nil=>exact start
  | cons p ps ih=>
    have h:W.PendingSimple (ps++p::rest):=by
      intro e f s t
      have transfer (u:W.E) (mark:W.Touches ((p::ps)++rest) u):W.Touches (ps++p::rest) u:=by
        obtain ⟨q,mem,side⟩:=mark
        exact ⟨q,by simp only [List.cons_append,List.mem_cons,List.mem_append] at mem ⊢;tauto,side⟩
      exact (start e f s t).imp id (Or.imp (transfer e) (transfer f))
    exact added (Schedule.build W rank ps) p _ rest (ih (p::rest) h)

end PlaneCover
namespace Occurrence
theorem simple {n m:ℕ} (T:ExactTable n m) (live:T.Live):
    Function.Injective (fun e=>((crossed T).net.G.src e,(crossed T).net.G.dst e)):=by
  have start:(Base.wired n m).PendingSimple (route T++[]):=by
    intro e f s t
    rcases Base.duplicates e f s t with eq|⟨l,side⟩
    · exact .inl eq
    obtain ⟨p,hp,hit⟩:=T.pair_coverage live l
    have mem:p∈route T++[]:=List.mem_append_left [] ((perm T).mem_iff.mpr hp)
    have touched:(Base.wired n m).Touches (route T++[]) ((Base.wired n m).signal l):=
      ⟨p,mem,hit.imp (congrArg (Base.wired n m).signal) (congrArg (Base.wired n m).signal)⟩
    rcases side with rfl|rfl
    · exact .inr (.inl touched)
    · exact .inr (.inr touched)
  intro e f eq
  rcases PlaneCover.scheduled (Base.wired n m) target (route T) [] start e f (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    with same|⟨_,h,_⟩|⟨_,h,_⟩
  · exact same
  · cases h
  · cases h
end Occurrence
end Paper7.DegreeThreeHamiltonian.PlaneCross
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence.simple
