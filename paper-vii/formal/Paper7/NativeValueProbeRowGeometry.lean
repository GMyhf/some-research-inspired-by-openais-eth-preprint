import Paper7.NativeValueProbeSlots
import Paper7.NativeValueProbeDirectLaw
import Paper7.NativeMatrixRowMachine

/-! A row scan visits the original edge list in its printed order.
Edges of other packets contribute zero. At equal packets it contributes
the unique physical column, for all parallel and isolated cases. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeRow
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativePhysicalSlots NativePackets NativeNetwork
open scoped BigOperators
set_option maxHeartbeats 700000
attribute [local irreducible] PermissionModulusLift.lifted
section Collection
variable {a B n:ℕ} {G:Layout a B} (e:Fin n≃Col G) (p:Fin B) (d:Fin (G.cols p))
def pickCol (z:Col G):Fin (G.cols p):=if h:z.1=p then Fin.cast (congrArg G.cols h) z.2 else d
def colAt (j:Fin n):Fin (G.cols p):=pickCol p d (e j)
def on (x:Fin n→Bool) (j:Fin n):Bool:=decide ((e j).1=p) && x j
theorem gather {R:Type} [AddCommMonoid R] (x:Fin n→Bool) (K:Fin (G.cols p)→R):
    (∑j:Fin n,if on e p x j then K (colAt e p d j) else 0)=∑j:Fin (G.cols p),if x (e.symm ⟨p,j⟩) then K j else 0:=by
  let f:=fun j:Fin n=>if on e p x j then K (colAt e p d j) else 0
  apply (e.symm.sum_comp f).symm.trans
  change (∑z:Col G,f (e.symm z))=_
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single p]
  · apply Finset.sum_congr rfl;intro j _
    have choose:colAt e p d (e.symm ⟨p,j⟩)=j:=by
      unfold colAt;rw [e.apply_symm_apply];simp [pickCol]
    simp [f,on,choose]
  · intro t _ diff
    apply Finset.sum_eq_zero;intro j _
    simp [f,on,diff]
  · intro absent;exact False.elim (absent (Finset.mem_univ _))
theorem projected (f:(b:Fin B)→Fin (G.cols b)→ℕ) (j:Fin n):
    f p (colAt e p d j)=if (e j).1=p then f (e j).1 (e j).2 else f p d:=by
  unfold colAt pickCol;generalize e j=z
  obtain ⟨b,c⟩:=z;by_cases h:b=p
  · subst b;simp
  · simp [h]
end Collection

abbrev Edge:=(v:ProbeDirect.Draw)×Fin (ProbeDirect.edges v.1)
abbrev At (r:Edge):=r.1.1
abbrev G (r:Edge):=(At r).level.F.P
abbrev F (r:Edge):=(At r).level.F
abbrev seat (r:Edge):=(F r).rowWire.symm r.2
abbrev p (r:Edge):=(seat r).1
abbrev i (r:Edge):=(seat r).2
abbrev loc (r:Edge):=ProbeSlots.placement_ (At r)
abbrev cols (r:Edge) (j:Fin (ProbeDirect.edges (At r))):Fin ((G r).cols (p r)):=colAt (F r).colWire.symm (p r) (i r) j
def same (r:Edge) (j:Fin (ProbeDirect.edges (At r))):Bool:=decide ((loc r j).1=(loc r r.2).1)
def flag (r:Edge) (j:Fin (ProbeDirect.edges (At r))):Bool:=same r j && (ProbeDirect.cut r.1).1 j

theorem row_slot (r:Edge):((G r).rowSlot (p r) (i r)).val=(loc r r.2).2.val:=
  congrArg (fun u=>u.2.val) (same_seat (loc r) r.2)
theorem col_slot (r:Edge) (j:Fin (ProbeDirect.edges (At r))):
    ((G r).colSlot (p r) (cols r j)).val=if same r j then (loc r j).2.val else (loc r r.2).2.val:=by
  let q:=At r;let F:=F r
  have R:(F.colWire.symm r.2).1=(loc r r.2).1:=rfl
  have J:(F.colWire.symm j).1=(loc r j).1:=rfl
  have js:(F.P.colSlot (F.colWire.symm j).1 (F.colWire.symm j).2).val=(loc r j).2.val:=
    congrArg (fun u=>u.2.val) (same_seat (loc r) j)
  have got:=projected F.colWire.symm (p r) (i r) (fun b t=>(F.P.colSlot b t).val) j
  change ((G r).colSlot (p r) (cols r j)).val=(if _ then _ else _) at got
  apply got.trans
  have last_:((G r).colSlot (p r) (i r)).val=(loc r r.2).2.val:=row_slot r
  change (if (loc r j).1=(loc r r.2).1 then _ else _)=_
  by_cases h:(loc r j).1=(loc r r.2).1
  · simp only [same,h,if_true,decide_true];exact js
  · simp only [same,h,if_false,decide_false,Bool.false_eq_true];exact last_

theorem sum (r:Edge) {R:Type} [CommRing R] (K:MatrixEntry (G r) R):
    (∑j,if flag r j then K (p r) (i r) (cols r j) else 0)=
      form (G r) K (p r) ((colEquiv (F r) (ProbeDirect.cut r.1).1) (p r)) (i r):=
  gather (F r).colWire.symm (p r) (i r) (ProbeDirect.cut r.1).1 (K (p r) (i r))
end Paper7.NativeValueOracle.ProbeRow
#print axioms Paper7.NativeValueOracle.ProbeRow.sum
#print axioms Paper7.NativeValueOracle.ProbeRow.col_slot
