import Paper7.AlgebraPermissionDiagonalMasked
import Paper7.AlgebraPermissionDiagonalPairing
import Paper7.AlgebraPermissionDiagonalRows

/-! Lift arbitrary segment-end inputs onto the real augmented
ordinary CNF. Every auxiliary clause end and both ends of an
unmatched auxiliary variable are physically set to zero. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionDiagonalPins
open DefinitionalCNF CNFCloning PermissionUniversalAux PermissionDiagonalCNF PermissionDiagonalPorts
  PermissionDiagonalMatching PermissionDiagonalOrder PermissionDiagonalPairing
open scoped Classical
variable {V:Type} (F:CNF V) (k:ℕ)
local notation "e" => numbering F
local notation "g" => copies (total F) k
local notation "A" => Segments F k
local notation "P" => all_ F k
abbrev lifted (z:A×Bool→Bool):Position (actual F g)×Bool→Bool:=PermissionDiagonalMasked.lift P z
theorem on (z:A×Bool→Bool) (a:A) (s:Bool):lifted F k z (P (.inl a,s))=z (a,s):=
  PermissionDiagonalMasked.yes P .. 
theorem off (z:A×Bool→Bool) (u:Rest (Position F) (total F) k) (s:Bool):lifted F k z (P (.inr u,s))=false:=
  PermissionDiagonalMasked.no P .. 

theorem old_false (z:A×Bool→Bool) (u:Position F):
    lifted F k z (port F g (.inl u),false)=z ((u,0),false):=by
  rw [←PermissionDiagonalMatching.first F e k,←PermissionDiagonalPairing.segment];apply on

theorem old_true (z:A×Bool→Bool) (u:Position F):
    lifted F k z (port F g (.inl u),true)=z ((u,Fin.last k),true):=by
  rw [←PermissionDiagonalMatching.last F e k,←PermissionDiagonalPairing.segment];apply on

theorem left (z:A×Bool→Bool) (u:Position F) (i:Fin k):
    let q:=assign e k (u,i)
    lifted F k z (port F g (.inr (q.1,q.2,false)),false)=z ((u,i.castSucc),true):=by
  dsimp only;rw [←joint_left F e k,←PermissionDiagonalPairing.segment];apply on
theorem right (z:A×Bool→Bool) (u:Position F) (i:Fin k):
    let q:=assign e k (u,i)
    lifted F k z (port F g (.inr (q.1,q.2,true)),false)=z ((u,i.succ),false):=by
  dsimp only;rw [←joint_right F e k,←PermissionDiagonalPairing.segment];apply on

theorem newSpare (i:Extra (total F) k) (t b:Bool):
    let q:=varOrder e k (.inr i)
    P (.inr (.inr (i,t)),b)=(port F g (.inr (q.1,q.2,t)),b):=rfl

theorem usedSpare (u:Position F) (i:Fin k) (b:Bool):
    let q:=assign e k (u,i)
    P (.inr (.inl (u,i)),b)=(port F g (.inr (q.1,q.2,if b then !(literal i) else literal i)),true):=by
  dsimp only
  change (port F g (mapped e k (.inl (u,some (i,if b then !(literal i) else literal i)))),true)=_
  rw [selected_site];rfl

theorem unused (z:A×Bool→Bool) (i:Extra (total F) k) (t b:Bool):
    let q:=varOrder e k (.inr i)
    lifted F k z (port F g (.inr (q.1,q.2,t)),b)=false:=by
  dsimp only;rw [←newSpare F k];apply off

theorem clause (z:A×Bool→Bool) (i:Fin g) (s t:Bool):
    lifted F k z (port F g (.inr (i,s,t)),true)=false:=by
  obtain ⟨⟨u,j⟩|m,eq⟩:=(varOrder e k).surjective (i,s)
  · rw [used] at eq
    have prev (b:Bool):lifted F k z
        (port F g (.inr ((assign e k (u,j)).1,(assign e k (u,j)).2,if b then !(literal j) else literal j)),true)=false:=by
      rw [←usedSpare F k];apply off
    specialize prev (decide (t≠literal j))
    rw [eq] at prev
    cases t <;> cases b:literal j <;> simpa [b] using prev
  · have z':=unused F k z m t true
    rw [eq] at z';exact z'

#print axioms old_true
#print axioms right
#print axioms unused
#print axioms clause
end Paper7.PermissionDiagonalPins
