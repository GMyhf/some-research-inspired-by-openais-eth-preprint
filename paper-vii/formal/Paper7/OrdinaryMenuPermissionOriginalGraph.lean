import Paper7.OrdinaryMenuPermissionPhysicalPair
import Paper7.OrdinaryMenuPermissionPresentation
import Paper7.GlobalParityHamiltonianPermission

/-! Interpret a restricted bare sign word as the adjacency matrix on its
own original vertex set. The first positive permission of each arc is
the matrix entry. Every other copy and each negative permission is open. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.OriginalGraph
open PermanentEncoding HCSwitch HCPermissions OrdinaryPermissions GlobalParityHamiltonianPermission
open GlobalParityHamiltonianHard OrdinaryMenuPublic.PermissionPresentation
open scoped Classical
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw HCPermissions.immutable

def first (j:PermissionRaw.Job):Fin j.K:=⟨0,by rw [j.clock];exact PrintedWidths.positive_copies _⟩
def graph (j:PermissionRaw.Job) (v w:Fin (j.d+1)):Bool:=
  if h:loopless (j.d+1) v w=true then j.s (.inr (⟨(v,w),h⟩,first j)) else false

theorem diag (j:PermissionRaw.Job) (v:Fin (j.d+1)):graph j v v=false:=by simp [graph,loopless]
theorem selected (j:PermissionRaw.Job) (e:Edge (loopless (j.d+1))):gate (graph j) e=j.s (.inr (e,first j)):=by
  simp only [gate,graph,dif_pos e.property]

def encoded {d K:ℕ} (copy:Fin K) (G:Fin (d+1)→Fin (d+1)→Bool):Chronological.signs d K:=
  bits (fun _=>true) (fun e i=>if i=copy then gate G e else true)

private theorem count_at {d K:ℕ} (copy:Fin K) (G:Fin (d+1)→Fin (d+1)→Bool) (noLoop:∀i,G i i=false):
    Nat.card (model (immutable (loopless (d+1)) 0 (encoded copy G)))=Nat.card (Supported G):=by
  rw [encoded,Nat.card_eq_fintype_card,full_cube,←Nat.card_eq_fintype_card]
  exact Nat.card_congr (filtered G noLoop)

theorem entrywise (j:PermissionRaw.Job) (negative:∀e,j.s (.inl e)=true)
    (others:∀(e:Edge (loopless (j.d+1))) (i:Fin j.K), (0 < i.val) → j.s (.inr (e,i))=true):j.s=encoded (first j) (graph j):=by
  funext pin
  rcases pin with e|⟨e,i⟩
  · exact negative e
  · change j.s (.inr (e,i))=(if i=first j then gate (graph j) e else true)
    by_cases h:i=first j
    · rw [if_pos h,h,selected]
    · rw [if_neg h]
      apply others
      apply Nat.pos_of_ne_zero
      exact fun hi=>h (Fin.ext hi)

theorem count (j:PermissionRaw.Job) (negative:∀e,j.s (.inl e)=true)
    (others:∀(e:Edge (loopless (j.d+1))) (i:Fin j.K), (0 < i.val) → j.s (.inr (e,i))=true):
    Nat.card (model (formula j).F)=Nat.card (Supported (graph j)):=by
  have old_:=OrdinaryMenuPublic.PermissionPresentation.Job.original_count ⟨j.d,j.K,j.s⟩
  change Nat.card (model (GlobalParityCompleteHost.form j.d (Nat.clog 2 (j.d+1)) j.K j.s))=
    Nat.card (model (immutable (loopless (j.d+1)) 0 j.s)) at old_
  exact old_.trans ((congrArg (fun s:Chronological.signs j.d j.K=>Nat.card (model (immutable (loopless (j.d+1)) 0 s)))
    (entrywise j negative others)).trans (count_at (first j) (graph j) (diag j)))

def ofGraph {d:ℕ} (G:Fin (d+1)→Fin (d+1)→Bool):PermissionRaw.Job:=
  ofSigns d (encoded ⟨0,PrintedWidths.positive_copies _⟩ G)

theorem own_order {d:ℕ} (G:Fin (d+1)→Fin (d+1)→Bool): (ofGraph G).d=d:=rfl
theorem own_matrix {d:ℕ} (G:Fin (d+1)→Fin (d+1)→Bool) (noLoop:∀i,G i i=false):graph (ofGraph G)=G:=by
  funext i k
  change (if h:loopless (d+1) i k=true then
    (encoded (⟨0,PrintedWidths.positive_copies _⟩:Fin (PhysicalCells.printedK (d+1))) G)
      (.inr (⟨(i,k),h⟩,first (ofGraph G))) else false)=G i k
  by_cases same:i=k
  · subst k
    rw [dif_neg (show ¬loopless (d+1) i i=true from by simp [loopless]),noLoop]
  · rw [dif_pos (show loopless (d+1) i k=true from decide_eq_true same)]
    simp only [encoded,bits,Sum.elim_inr,first,ofGraph,ofSigns,gate,if_true]

theorem reflected_word (j:PermissionRaw.Job) (negative:∀e,j.s (.inl e)=true)
    (others:∀(e:Edge (loopless (j.d+1))) (i:Fin j.K), (0 < i.val) → j.s (.inr (e,i))=true) (k:ℕ) (active:Chronological.dimension j.d=k+2) (i:Fin (k+2+1)):
    (reflected j k active).val.testBit i.val=(Nat.card (Supported (graph j))).testBit i.val:=by
  let H:=pairGeometry j.d k active
  have shown:=H.postedDigits (surface j) (same_incidence j k active) (Fintype.card (Fin (Chronological.shape j.d).n)+H.units) i
  exact shown.trans (congrArg (fun n:ℕ=>n.testBit i.val) ((actual_count j).trans (count j negative others)))

#print axioms count
#print axioms own_matrix
#print axioms reflected_word
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.OriginalGraph
