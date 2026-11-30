import Paper7.DegreeThreePlaneDeckExtent
import Paper7.DegreeThreePlaneLineCarry

/-! The complete crossbar phase, including both outer terminals and
its published four new rail slots. All statements refer to the actual
named edges used by the proved spanning-tour equivalence. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {W:Wired L}
theorem compiled_slots {L:Type} (C:Code L) (ps:List (Wired.Pair L)):(compileCode C ps).m=C.m+14*ps.length:=by
  induction ps generalizing C with
  | nil=>rfl
  | cons p ps ih=>rw [compileCode,ih];change C.m+14+14*ps.length=_;rw [List.length_cons];omega

theorem nonempty_extent {C:Code L} (R:View W C) (ps:List (Wired.Pair L)) (yes:ps≠[]) (e:W.E):
    (compileView R ps).e ((LineTails.nonempty W true true ps yes).extent e)=carry C.m (R.e e) (coordinates C ps):=by
  cases ps with
  | nil=>exact (yes rfl).elim
  | cons p ps=>exact run_extent R p ps e
theorem nonempty_beam {C:Code L} (R:View W C) (ps:List (Wired.Pair L)) (yes:ps≠[]) (r:Fin 4):
    (compileView R ps).e ((LineTails.nonempty W true true ps yes).beam r)=C.m+14*(ps.length-1)+(rung r).val:=by
  cases ps with
  | nil=>exact (yes rfl).elim
  | cons p ps=>exact run_beam R p ps r

def tracks (a:W.E) (es:List (W.E×Bool)) (i:ℕ):W.E:=(Frontier.data es a i).1
def sides (a:W.E) (es:List (W.E×Bool)) (i:ℕ):Bool:=(Frontier.data es a i).2

theorem path_slots (P:Presentation W) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)):
    (P.path a b ne es).code.m=P.code.m+18*es.length+14:=by
  change (compileCode (deckCode (allCode P.view) _ es.length) (Passage.line es.length a b ne)).m=_
  rw [compiled_slots,deck_slots];simp only [Passage.line,List.length_ofFn];change P.code.m+4*es.length+14*(es.length+1)=_;omega

theorem path_ops (P:Presentation W) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool))
    (uniq:Function.Injective (fun i:Fin es.length=>tracks a es i.val))
    (na:∀i<es.length,tracks a es i≠a) (nb:∀i<es.length,tracks a es i≠b):
    path P.view a b ne es=List.ofFn (fun i:Fin es.length=>.single (P.view.e (tracks a es i.val)))++
      List.ofFn (fun i:Fin (es.length+1)=>.link (firstSlot P.code.m (P.view.e a) i.val) (lastSlot P.code.m (P.view.e b) es.length i.val)):=by
  let tr:=tracks a es
  change splits (allCode P.view) tr es.length++links (deckCode (allCode P.view) tr es.length) _=_
  rw [splits_distinct (allView P.view) tr _ uniq,linking,line_coords (allView P.view) tr a b ne es.length na nb,List.map_ofFn];rfl

theorem path_extent (P:Presentation W) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool))
    (hard:∀v∈es,∀z:W.G.Tour,z.Uses v.1) (na:∀i<es.length,tracks a es i≠a) (nb:∀i<es.length,tracks a es i≠b) (e:W.E):
    (P.path a b ne es).view.e ((Frontier.original W a b ne es true true hard).extent e)=
      traffic P.code.m (P.view.e a) (P.view.e b) es.length (after (allCode P.view) (tracks a es) (sides a es) (P.view.e e) es.length):=by
  let U:=Frontier.all W;let tr:=tracks a es;let side:=sides a es;let k:=es.length
  have force:∀i<k,∀t:U.G.Tour,t.Uses (U.signal (tr i)):=by
    intro i hi t;change t.Uses ((Frontier.data es a i).1);rw [Frontier.data_at es a i hi];exact hard _ (List.getElem_mem hi) t
  let rs:=DeckTails.build U tr side k force
  let R:=deckView (allView P.view) tr k
  let line:=Passage.line k a b ne
  have non:line≠[]:=by intro h;have z:=congrArg List.length h;change (List.ofFn _).length=0 at z;rw [List.length_ofFn] at z;omega
  have first_:=deck_extent (allView P.view) tr side k force e
  have h:=nonempty_extent R line non (rs.extent e)
  apply h.trans
  change carry (deckCode (allCode P.view) tr k).m ((deckView (allView P.view) tr k).e (rs.extent e)) (coordinates (deckCode (allCode P.view) tr k) line)=_
  change R.e (rs.extent e)=after (allCode P.view) tr side (P.view.e e) k at first_
  change carry (deckCode (allCode P.view) tr k).m (R.e (rs.extent e)) (coordinates (deckCode (allCode P.view) tr k) line)=_
  rw [deck_slots,first_,line_coords (allView P.view) tr a b ne k na nb];rfl

theorem path_beam (P:Presentation W) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool))
    (hard:∀v∈es,∀z:W.G.Tour,z.Uses v.1) (r:Fin 4):
    (P.path a b ne es).view.e ((Frontier.original W a b ne es true true hard).beam r)=P.code.m+18*es.length+(rung r).val:=by
  let tr:=tracks a es;let k:=es.length;let R:=deckView (allView P.view) tr k;let line:=Passage.line k a b ne
  have non:line≠[]:=by intro h;have z:=congrArg List.length h;change (List.ofFn _).length=0 at z;rw [List.length_ofFn] at z;omega
  apply (nonempty_beam R line non r).trans
  change (deckCode (allCode P.view) tr k).m+14*(line.length-1)+_= _
  rw [deck_slots];simp only [line,Passage.line,List.length_ofFn,Nat.add_sub_cancel]
  change P.code.m+4*k+14*k+_= _;dsimp only [k];omega
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.path_extent
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.path_ops
