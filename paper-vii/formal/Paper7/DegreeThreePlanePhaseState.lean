import Paper7.DegreeThreePlanePathNames
import Paper7.DegreeThreePlaneAcrossNames

/-! Closed slot addresses for the actual growing state at every
occurrence. The crossing list is read in order, and may be empty. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Phase
open PlaneCross PlaneCross.Physical Trace
open scoped Classical
variable {L:Type} {W:Wired L} {ps:List (Wired.Pair L)}
variable (s:Growing.State W ps) (P:Presentation s.net) (p:Wired.Pair L) (xs:List (Fin ps.length))
def port (e:W.E):ℕ:=P.view.e (s.ports e)
def rail (j:Fin ps.length) (r:Fin 4):ℕ:=P.view.e (s.tracks (j,r))
abbrev a: s.net.E:=s.ports (W.signal p.val.1)
abbrev b: s.net.E:=s.ports (W.signal p.val.2)
abbrev seg:=Growing.across s xs
abbrev R:=Frontier.original s.net (a s p) (b s p) (Growing.signals s p).property (seg s xs) true true (Growing.across_forced s xs)
abbrev next:=Presentation.stage s P p xs

theorem size:(next s P p xs).code.m=P.code.m+(14+72*xs.length):=by
  apply (path_slots P (a s p) (b s p) (Growing.signals s p).property (seg s xs)).trans
  rw [Growing.across_length];omega
theorem fresh (no:xs.Nodup):Fresh (tracks (a s p) (seg s xs)) (seg s xs).length:=
  fresh_fins _ (track_unique s xs _ no)
theorem away (e:W.E):∀i<(seg s xs).length,tracks (a s p) (seg s xs) i≠s.ports e:=
  not_port s xs (a s p) e
def linksAt (m A B k:ℕ):List Op:=List.ofFn (fun i:Fin (k+1)=>.link (firstSlot m A i.val) (lastSlot m B k i.val))

theorem stageOps (no:xs.Nodup):phase s P p xs=
    xs.flatMap (fun j=>List.ofFn (fun r:Fin 4=>Op.single (rail s P j r)))++
    linksAt P.code.m (port s P (W.signal p.val.1)) (port s P (W.signal p.val.2)) (4*xs.length):=by
  apply (path_ops P (a s p) (b s p) (Growing.signals s p).property (seg s xs) (track_unique s xs _ no)
    (away s p xs _) (away s p xs _)).trans
  apply congrArg₂ List.append
  · let f:=fun z:s.net.E×Bool=>Op.single (P.view.e z.1)
    calc
      _ = List.ofFn (fun i:Fin (seg s xs).length=>f ((seg s xs)[i.val])):=by
        apply congrArg List.ofFn;funext i;unfold Trace.tracks;rw [Frontier.data_at _ _ _ i.isLt]
      _ = (seg s xs).map f:=List.ofFn_getElem_eq_map _ _
      _ = _:=by
        change (xs.flatMap _).map _=_
        simp only [List.map_flatMap,List.map_ofFn];rfl
  · exact congrArg (linksAt P.code.m _ _) (Growing.across_length s xs)

theorem port_split (no:xs.Nodup) (e:W.E):
    after (allCode P.view) (tracks (a s p) (seg s xs)) (sides (a s p) (seg s xs)) (port s P e) (seg s xs).length=port s P e:=by
  apply unchanged (allView P.view) _ _ _ _ (fresh s p xs no)
  intro i cap h
  exact away s p xs e i cap ((P.view.e_inj h).symm)

theorem ports (no:xs.Nodup) (e:W.E):
    port (Growing.add s p xs) (next s P p xs) e=
      if e=W.signal p.val.1 then P.code.m+16*xs.length+1 else
      if e=W.signal p.val.2 then P.code.m+72*xs.length+3 else port s P e:=by
  apply (path_extent P (a s p) (b s p) (Growing.signals s p).property (seg s xs) (Growing.across_forced s xs)
    (away s p xs _) (away s p xs _) (s.ports e)).trans
  change traffic P.code.m (port s P (W.signal p.val.1)) (port s P (W.signal p.val.2)) _ (after _ _ _ (port s P e) _)=_
  rw [port_split s P p xs no,Growing.across_length]
  have aa:port s P (W.signal p.val.1)<P.code.m:=P.view.e_lt (a s p)
  have bb:port s P (W.signal p.val.2)<P.code.m:=P.view.e_lt (b s p)
  have inj:Function.Injective (port s P):=P.view.e_inj.comp s.ports.injective
  by_cases f:e=W.signal p.val.1
  · subst e;rw [if_pos rfl,traffic_first aa bb];omega
  by_cases g:e=W.signal p.val.2
  · subst e;rw [if_neg f,if_pos rfl,traffic_last aa bb (fun h=>f (inj h).symm)];omega
  · rw [if_neg f,if_neg g];exact traffic_old (P.view.e_lt (s.ports e)) (fun h=>f (inj h)) (fun h=>g (inj h))
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Phase
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Phase.stageOps
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Phase.ports
