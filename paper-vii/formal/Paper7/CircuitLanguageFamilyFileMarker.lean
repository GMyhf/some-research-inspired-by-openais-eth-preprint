import Paper7.CircuitLanguageTrackPairs
import Paper7.WordMultiTapeMeasuredJoin
import Paper7.WordMultiTapePlacedState

/-! The two private tracks follow the real output head. Before the
original machine starts, a two-step finite control marks cell minus
one. After it halts the same head walks backwards, copying each data
bit and recording its occupancy, then removes its private marker. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyFile.Home
open WordSimulation.MultiTape
inductive Phase | first | scan | done deriving DecidableEq
def glyph : Phase→Fin 2→Bool
  | .first=>![false,false] | .scan=>![true,false] | .done=>![true,true]
def zeroes : ℤ→Fin 2→Bool:=fun _ _=>false
def marked : ℤ→Fin 2→Bool:=Function.update zeroes (-1) ![false,true]
def medium (out : Fin k) (C : Config q k 2) (aux : ℤ→Fin 2→Bool) (i : Fin k) (z : ℤ) : Fin 4→Bool:=
  ![C.tape i z 0,C.tape i z 1,if i=out then aux z 0 else false,if i=out then aux z 1 else false]
def frame (C : Config q k 2) (out : Fin k) (phase : Phase) (pos : ℤ) (aux : ℤ→Fin 2→Bool):Config 2 k 4:=
  ⟨glyph phase,fun i=>if i=out then pos else C.head i,medium out C aux⟩
def command (out : Fin k) (phase : Phase) (dir : Fin 3) (v : Query 2 k 4→Bool) (data : Fin 2→Bool):Action 2 k 4:=
  ⟨glyph phase,fun i h=>if i=out ∧ h=2 then data 0 else if i=out ∧ h=3 then data 1 else v (.inr (i,h)),
   fun i=>if i=out then dir else 1⟩
def kept (out : Fin k) (v : Query 2 k 4→Bool):Fin 2→Bool:=![v (.inr (out,2)),v (.inr (out,3))]
def rule (prepare : Bool) (out : Fin k) (v : Query 2 k 4→Bool):Option (Action 2 k 4):=
  if v (.inl 1) then none else if v (.inl 0) then
    if prepare then some (command out .done 2 v ![false,true])
    else if v (.inr (out,3)) then some (command out .done 2 v ![false,false])
    else some (command out .scan 0 v ![v (.inr (out,0)),true])
  else some (command out .scan 0 v (kept out v))
def worker (prepare : Bool) (out : Fin k):Machine 2 k 4:=
  ⟨Vector.ofFn (fun j=>rule prepare out (decodeKey j))⟩
theorem fetched (prepare : Bool) (out : Fin k) (C : Config 2 k 4):
    (worker prepare out).table[code (read C)]=rule prepare out (read C):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]

theorem applied (C : Config q k 2) (out : Fin k) (p n : Phase) (pos : ℤ) (aux : ℤ→Fin 2→Bool)
    (dir : Fin 3) (data : Fin 2→Bool):
    let S:=frame C out p pos aux
    applyAction (command out n dir (read S) data) S=frame C out n (pos+displacement dir) (Function.update aux pos data):=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;by_cases here:i=out <;>simp [frame,command,here,displacement]
  · funext i z h
    by_cases here:i=out
    · subst i
      by_cases loc:z=pos
      · subst z;fin_cases h <;>simp [frame,command,medium,WordSimulation.MultiTape.read,Function.update]
      · fin_cases h <;>simp [frame,medium,Function.update,loc]
    · by_cases loc:z=C.head i
      · subst z;fin_cases h <;>simp [frame,command,medium,WordSimulation.MultiTape.read,here]
      · fin_cases h <;>simp [frame,medium,here,loc]

theorem transition (prep : Bool) (C : Config q k 2) (out : Fin k) (p n : Phase) (pos : ℤ) (aux : ℤ→Fin 2→Bool)
    (dir : Fin 3) (data : Fin 2→Bool)
    (ok : let v:=read (frame C out p pos aux);rule prep out v=some (command out n dir v data)):
    step (worker prep out) (frame C out p pos aux)=frame C out n (pos+displacement dir) (Function.update aux pos data):=by
  unfold step result;rw [fetched,ok];exact applied ..

theorem saved (C : Config q k 2) (out : Fin k) (p : Phase) (pos : ℤ) (aux : ℤ→Fin 2→Bool):
    kept out (read (frame C out p pos aux))=aux pos:=by
  funext h;fin_cases h <;> simp [kept,WordSimulation.MultiTape.read,frame,medium]
theorem first (prep : Bool) (C : Config q k 2) (out : Fin k) (pos : ℤ) (aux : ℤ→Fin 2→Bool):
    step (worker prep out) (frame C out .first pos aux)=frame C out .scan (pos-1) aux:=by
  simpa only [show displacement 0=(-1:ℤ) from rfl,Int.sub_eq_add_neg,Function.update_eq_self] using
    transition prep C out .first .scan pos aux 0 (aux pos) (by change some (command out .scan 0 _ (kept out _))=some (command out .scan 0 _ _);rw [saved])
theorem stopped (prep : Bool) (C : Config q k 2) (out : Fin k) (pos : ℤ) (aux : ℤ→Fin 2→Bool):
    (worker prep out).table[code (read (frame C out .done pos aux))]=none:=by rw [fetched];rfl
theorem prepare (C : Config q k 2) (out : Fin k) :
    run (worker true out) (frame C out .first 0 zeroes) 2=frame C out .done 0 marked:=by
  have next:=transition true C out .scan .done (-1) zeroes 2 (![false,true]) rfl
  change step _ (step _ (frame C out .first 0 zeroes))=_
  rw [first];exact next

end Paper7.CircuitLanguages.Preparation.FamilyFile.Home
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.Home.prepare

