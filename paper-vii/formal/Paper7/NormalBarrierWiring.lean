import Paper7.NormalBarrierFingerprint
import Paper7.NormalBarrierBitBlocks

/-! The explicit new two-ended topology. Each named wire is replaced by
two segments at an equality tap and supplies one extra copy wire. Each
state bit joins consecutive block/endpoint sites. -/

noncomputable section
namespace Paper7.NormalBarrier.BitPath
open Fingerprint StatePath

abbrev Edge (E:Type*) (w m b:ℕ) := E⊕(Fin w⊕(Fin w⊕(Fin (m+1)×Fin b)))
abbrev Site (S:Type*) (w m:ℕ) := S⊕(Fin w⊕(Fin m⊕Bool))
abbrev old {E:Type*} {w m b:ℕ} (e:E) : Edge E w m b := .inl e
abbrev stub {E:Type*} {w m b:ℕ} (i:Fin w) : Edge E w m b := .inr (.inl i)
abbrev copy {E:Type*} {w m b:ℕ} (i:Fin w) : Edge E w m b := .inr (.inr (.inl i))
abbrev bundle {E:Type*} {w m b:ℕ} (j:Fin (m+1)) (h:Fin b) : Edge E w m b := .inr (.inr (.inr (j,h)))
abbrev prior {S:Type*} {w m:ℕ} (s:S) : Site S w m := .inl s
abbrev tap {S:Type*} {w m:ℕ} (i:Fin w) : Site S w m := .inr (.inl i)
abbrev gate {S:Type*} {w m:ℕ} (j:Fin m) : Site S w m := .inr (.inr (.inl j))
abbrev start {S:Type*} {w m:ℕ} : Site S w m := .inr (.inr (.inr false))
abbrev finish {S:Type*} {w m:ℕ} : Site S w m := .inr (.inr (.inr true))

variable {E S:Type*} {w b:ℕ}
def wireAt (H:Host E S w) (e:E) : Option (Fin w) := by
  classical exact if h:∃i,H.wire i=e then some h.choose else none

theorem wireAt_sound (H:Host E S w) {e:E} {i:Fin w} (hit:wireAt H e=some i) : H.wire i=e := by
  classical
  unfold wireAt at hit
  split_ifs at hit with h
  · exact (Option.some.inj hit) ▸ h.choose_spec

theorem wireAt_named (H:Host E S w) (distinct:Function.Injective H.wire) (i:Fin w) :
    wireAt H (H.wire i)=some i := by
  classical
  have existsI : ∃j,H.wire j=H.wire i := ⟨i,rfl⟩
  simp only [wireAt,dif_pos existsI,Option.some.injEq]
  exact distinct existsI.choose_spec

def before {m:ℕ} (j:Fin (m+1)) : Site S w m :=
  if h:0<j.val then gate ⟨j.val-1,by omega⟩ else start

def after {m:ℕ} (j:Fin (m+1)) : Site S w m :=
  if h:j.val<m then gate ⟨j.val,h⟩ else finish

def endpoint (H:Host E S w) : Edge E w (groups w b) b→Bool→Site S w (groups w b)
  | .inl e,false => prior (H.endpt e false)
  | .inl e,true => (wireAt H e).elim (prior (H.endpt e true)) tap
  | .inr (.inl i),false => tap i
  | .inr (.inl i),true => prior (H.endpt (H.wire i) true)
  | .inr (.inr (.inl i)),false => tap i
  | .inr (.inr (.inl i)),true => gate (block i)
  | .inr (.inr (.inr (j,_))),false => before j
  | .inr (.inr (.inr (j,_))),true => after j

@[simp] theorem before_succ {m:ℕ} (j:Fin m) : before (S := S) (w := w) j.succ=gate j := by simp [before]
@[simp] theorem before_zero {m:ℕ} : before (S := S) (w := w) (0:Fin (m+1))=start := by simp [before]
@[simp] theorem after_cast {m:ℕ} (j:Fin m) : after (S := S) (w := w) j.castSucc=gate j := by simp [after]
@[simp] theorem after_last (m:ℕ) : after (S := S) (w := w) (Fin.last m)=finish := by simp [after]

theorem extra_wires [Fintype E] (w b:ℕ) : Fintype.card (Edge E w (groups w b) b)≤Fintype.card E+3*w+2*b := by
  simp only [Edge,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
  have h := wire_count w b
  omega

end Paper7.NormalBarrier.BitPath

#print axioms Paper7.NormalBarrier.BitPath.extra_wires
