import Paper7.AlgebraPermissionExposedResponseAtlas
import Paper7.AlgebraPermissionExposedEarlyExtension
import Paper7.AlgebraPermissionExposedNativeQueries

/-! The complete incoming transcript contains the original formula
and exactly the genuine native bits for the calls that were issued.
Only a single end token per word separates consecutive answers. -/
namespace Paper7.PermissionExposedResponseSource
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionTransferRank PermissionTransferTables PermissionTransferPublicSchedule
  PermissionExposedNamedIncidence PermissionExposedNamedReply PermissionExposedGeometry PermissionExposedOrderedReplies
  PermissionExposedResponseTokens PermissionExposedResponseAtlas PermissionExposedPairStream
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)
def early:Prop:=h=0 ∨ []∈F
def S (p P dt:ℕ):=PermissionExposedOrderedRaw.bound n F.length h p P dt+w_ h
noncomputable def answers (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt i:ℕ):List Bool:=
  if early F then [] else replies F geo full j p P dt i
noncomputable def data (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):List Bool:=
  PermissionExposedRawPostCore.preBytes F++(if early F then [] else wire (replies F geo full j p P dt) (nrow h))
noncomputable def source (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):Input:=
  RawFamily.binarySource (by decide:7≤252) (PermissionExposedRawPostFile.dim F p P dt) (data F geo full j p P dt)
theorem original (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):
    let pre:=PermissionExposedRawPostCore.preBytes F
    view (memory (data F geo full j p P dt)) 0 pre.length=pre:=by
  let pre:=PermissionExposedRawPostCore.preBytes F
  apply Eq.trans _ (memory_view pre)
  rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
  rw [Nat.zero_add];exact prefix_memory pre _ i.val i.isLt

theorem empty_tokens (r:ℕ):tokens (fun _=>[]) r=List.replicate r endToken:=by
  induction r with
  | zero=>rfl
  | succ r ih=>rw [PermissionExposedResponseTokens.more,ih];change List.replicate r endToken++[endToken]=_;exact (List.replicate_succ' ..).symm
theorem actual (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt N:ℕ):
    Raw (PermissionExposedRawPostCore.preBytes F).length N (tokens (answers F geo full j p P dt) (nrow h))
      (memory (data F geo full j p P dt)):=by
  let pre:=PermissionExposedRawPostCore.preBytes F;let raw_:=replies F geo full j p P dt
  by_cases stop:early F
  · have x:answers F geo full j p P dt=fun _=>[]:=funext (fun i=>if_pos stop)
    rw [x,empty_tokens,data,if_pos stop,List.append_nil]
    intro i _
    have val:at_ (List.replicate (nrow h) endToken) i=endToken:=by
      by_cases inside:i<nrow h
      · simp only [at_,List.getElem?_eq_getElem (by simpa using inside:i<(List.replicate (nrow h) endToken).length),List.getElem_replicate,Option.getD_some]
      · have gone:(List.replicate (nrow h) endToken).length ≤ i :=by rw [List.length_replicate];omega
        simp only [at_,List.getElem?_eq_none gone,Option.getD_none]
    rw [val];exact ⟨memory_blank _ _ (.inr (by omega)),memory_blank _ _ (.inr (by omega))⟩
  · have x:answers F geo full j p P dt=raw_:=funext (fun i=>if_neg stop)
    rw [x,data,if_neg stop];exact PermissionExposedResponseAtlas.original pre (tokens raw_ (nrow h)) N
theorem capacity (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt i:ℕ) (hi:i<nrow h):
    (answers F geo full j p P dt i).length≤S F p P dt:=by
  rw [answers];split
  · exact Nat.zero_le _
  · let u:=axes h ⟨i,hi⟩
    rw [replies,dif_pos hi,frameAt]
    simp only [NativeBinary.encode,BitStream.low_length,List.length_nil,Nat.add_zero]
    exact ((point_precision F u p P dt).le.trans (PermissionExposedOrderedRaw.capacity F u p P dt)).trans (Nat.le_add_right ..)
theorem direct {q:ℕ} (G:CNF (Fin q)) (rest:List Bool):
    view (memory (PermissionExposedRawPostCore.preBytes G++rest)) (q+1) (write G).length=write G:=by
  unfold PermissionExposedRawPostCore.preBytes
  rw [List.append_assoc]
  let blank:=PermissionExposedPostState.blanks q
  have v:=suffix_view blank (write G++rest) 0 (write G).length
  have l:blank.length=q+1:=List.length_replicate
  rw [l,Nat.add_zero] at v;apply v.trans
  rw [view_ofFn];apply Eq.trans _ (List.ofFn_get (write G));apply congrArg List.ofFn;funext i
  rw [Nat.zero_add,prefix_memory _ rest _ i.isLt];exact memory_at _ i

#print axioms actual
#print axioms capacity
end Paper7.PermissionExposedResponseSource
